import Models.Discv5ShellNowLinuxRISCV64Replay

namespace Discv5.ShellNow.LinuxRISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)

def finished (place : Placement) (clock : ClockCompletion) (s t : Machine) (trace : List Observation) : Prop :=
  Replay place clock (pc s) (sp s) (link s) s trace t ∧ t.regs.get? .PC = some (link s)

/-- The caller leases sixteen bytes below its aligned stack pointer. The
target supplies synchronous Linux RV64 CLOCK_MONOTONIC completion at the
single trap and leaves no pending accesses to the lease after completion.
A successful clock sample has canonical nanoseconds and nonnegative seconds.
The Lean theorem covers every such reply, including errors and bounded
partial writes, independently of previous stack values. -/
structure Entry (place : Placement) (s : Machine) : Prop where
  ram : LinuxRAMBoundary place (pc s) (sp s) s
  image : ∀ i < imageBytes.length,
    place.executable.byteAt (pc s + BitVec.ofNat 64 i) = imageBytes[i]!
  codeExtent : (code (pc s)).Valid
  codeAlignment : (pc s).toNat % 4 = 0
  stackRoom : 16 ≤ (sp s).toNat
  stackExtent : (timespec (sp s)).Valid
  stackAlignment : (sp s).toNat % 16 = 0
  initialPC : s.regs.get? .PC = some (pc s)
  registers : ∃ rf, agrees s rf
  returnAligned : Sail.BitVec.access (link s) 0 = 0#1
  returnOutside : ¬(code (pc s)).Contains (link s)
  returnExecutable : place.executable.executable (link s)

def Granted (place : Placement) (s : Machine) (event : Observation) : Prop :=
  (∀ group ∈ event.fetches, ∀ i < group.2,
    (code (pc s)).Contains (group.1 + BitVec.ofNat 64 i) ∧
      place.executable.executable (group.1 + BitVec.ofNat 64 i)) ∧
  (∀ a w, event.read = some (a, w) → w = 8 ∧ a.toNat % w = 0 ∧
    Span (timespec (sp s)) a w ∧
    ∀ i < w, place.stackRead (a + BitVec.ofNat 64 i)) ∧
  (∀ a ∈ event.kernelWrites, (timespec (sp s)).Contains a ∧ place.stackWrite a)

def Peer (place : Placement) (s : Machine) (a : Address) : Prop :=
  place.ordinary a ∧ (∀ v, (code (pc s)).Contains v → place.backing v ≠ a) ∧
    ¬Owned place (sp s) a

def patch (s : Machine) (a : Address) (b : BitVec 8) : Machine :=
  {s with mem := s.mem.insert a.toNat b}

def publicOperands (reply : Reply) : Option (Address × Address) :=
  match reply with
  | .time t => some (t.seconds, t.nanoseconds)
  | .error .. => none

structure PublicEq (left right : Machine) (a b : ClockCompletion) : Prop where
  entry : pc left = pc right
  stack : sp left = sp right
  returnLink : link left = link right
  clock : publicOperands a.reply = publicOperands b.reply
  kernelWrites : a.bytes.map Prod.fst = b.bytes.map Prod.fst

/-- Instruction-table costs apply only to library-owned instructions. MUL
and DIVU can add public operand-dependent costs, with fixed second operands
1000 and 1000000 respectively. No elapsed time inside Linux is modeled.
The caller keeps scratch registers and temporary stack bytes private. -/
def modeledCost (cost : Observation → Nat) (mulCost divCost : Address → Address → Nat)
    (reply : Reply) (trace : List Observation) : Nat :=
  let user := (trace.filter (fun e => e.call.isNone)).map cost
  user.sum + match publicOperands reply with
  | none => 0
  | some (sec, nsec) => mulCost sec 1000 + divCost nsec 1000000

def requirements : Requirements where
  image := Discv5.ShellNow.LinuxRISCV64.image
  reference := ∀ place c s t events, Entry place s → finished place c s t events →
    t.regs.get? .x10 = some (reference c.reply)
  abi := ∀ place c s t events, Entry place s → finished place c s t events →
    Kept s t ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧ t.regs.get? .PC = some (link s)
  memorySafety := ∀ place c s t events, Entry place s → finished place c s t events →
    (∀ event ∈ events, Granted place s event) ∧
    ∀ a, ¬Owned place (sp s) a → t.mem[a.toNat]? = s.mem[a.toNat]?
  termination := ∀ place c s, Entry place s → ∃ t events, finished place c s t events ∧ events.length ≤ 18 ∧
    (∀ other trace, finished place c s other trace → other = t ∧ trace = events) ∧
    ∀ mid steps, Replay place c (pc s) (sp s) (link s) s steps mid → steps.length ≤ 18
  -- Disjoint ordinary-RAM peer actions commute with the user-visible
  -- completion of the synchronous clock call and its entire memory update.
  concurrency := ∀ place c s t events, Entry place s → finished place c s t events →
    ∀ a b, Peer place s a → ∃ after, finished place c (patch s a b) after events ∧
      after.regs.get? .x10 = t.regs.get? .x10 ∧ after.regs.get? .x2 = t.regs.get? .x2 ∧
      Kept t after ∧ after.mem = (patch t a b).mem
  publicTrace := ∀ left right c d a b af bf ta tb, Entry left a → Entry right b → PublicEq a b c d →
    finished left c a af ta → finished right d b bf tb → ta = tb
  disclosure := ∀ left right c d a b af bf ta tb, Entry left a → Entry right b → PublicEq a b c d →
    finished left c a af ta → finished right d b bf tb → af.regs.get? .x10 = bf.regs.get? .x10
  timing := ∀ cost mulCost divCost left right c d a b af bf ta tb,
    Entry left a → Entry right b → PublicEq a b c d →
    finished left c a af ta → finished right d b bf tb →
    modeledCost cost mulCost divCost c.reply ta = modeledCost cost mulCost divCost d.reply tb
  effects := ∀ place c s t events, Entry place s → finished place c s t events →
    events.filterMap Observation.call = [⟨113, 1, (timespec (sp s)).base⟩] ∧
    t.sailOutput = s.sailOutput ∧ t.tags = s.tags

end Discv5.ShellNow.LinuxRISCV64
