import Models.Discv5ShellClockRISCV64LinuxRegisters

namespace Discv5.ShellClock.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.ShellNow.LinuxRISCV64 (ClockCompletion)

def Finished (place : Placement) (clock : ClockCompletion) (random : RandomReply)
    (s t : Machine) (trace : List Observation) : Prop :=
  Replay place clock random (pc s) (destination s) (link s) s trace t ∧
    t.regs.get? .PC = some (link s)

/-- The caller leases an aligned 40-byte output Tick and the combined
80-byte stack extent. The loader supplies both executable images. The
environment supplies synchronous, eventual Linux completions; a short
copy, EINTR or other error releases its whole lease before returning.
The caller publishes the Tick only on status zero and retains failed
private output in scratch until discarding it. -/
structure Entry (place : Placement) (s : Machine) : Prop where
  boundary : RAMBoundary place (pc s) (sp s) (destination s) s
  image : ∀ i < imageBytes.length,
    place.imageView.byteAt (pc s + BitVec.ofNat 64 i) = imageBytes[i]!
  nestedImage : ∀ i < Discv5.ShellNow.LinuxRISCV64.imageBytes.length,
    place.imageView.byteAt (nestedBase (pc s) + BitVec.ofNat 64 i) =
      Discv5.ShellNow.LinuxRISCV64.imageBytes[i]!
  codeExtent : (code (pc s)).Valid
  childExtent : (nestedCode (pc s)).Valid
  codeRoom : 64 ≤ (pc s).toNat
  alignment : (pc s).toNat % 4 = 0
  stackRoom : 80 ≤ (sp s).toNat
  stackAlignment : (sp s).toNat % 16 = 0
  stackExtent : (frame (sp s)).Valid
  nestedExtent : (nestedFrame (sp s)).Valid
  tickExtent : (tick (destination s)).Valid
  outputAlignment : (destination s).toNat % 8 = 0
  stackSeparate : (frame (sp s)).Disjoint (nestedFrame (sp s))
  tickSeparate : (tick (destination s)).Disjoint (frame (sp s)) ∧
    (tick (destination s)).Disjoint (nestedFrame (sp s))
  initialPC : s.regs.get? .PC = some (pc s)
  fullRegs : ∃ rf, agrees s rf
  returnAligned : Sail.BitVec.access (link s) 0 = 0#1
  returnOutside : ¬executable (pc s) (link s)
  returnExecutable : place.imageView.executable (link s)

def outputRead (place : Placement) (s : Machine) (out : Address) (value : Tick) : Prop :=
  mappedBytes (dataView place s) out 8 = value.now ∧
  ∀ i < value.entropy.length, (dataView place s).byteAt ((entropy out).base + BitVec.ofNat 64 i) =
    value.entropy[i]!.toBitVec

def Restored (s t : Machine) : Prop :=
  t.regs.get? .x1 = s.regs.get? .x1 ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
  t.regs.get? .x9 = s.regs.get? .x9 ∧ t.regs.get? .x18 = s.regs.get? .x18 ∧
  t.regs.get? .x19 = s.regs.get? .x19 ∧ t.regs.get? .x20 = s.regs.get? .x20 ∧
  t.regs.get? .x21 = s.regs.get? .x21 ∧ t.regs.get? .x22 = s.regs.get? .x22

def ReadGrant (place : Placement) (s : Machine) (event : UserEvent) : Prop :=
  ∀ a w, event.read = some (a, w) → w = 8 ∧ a.toNat % w = 0 ∧ Span (frame (sp s)) a w ∧
    ∀ j < w, place.readable (a + BitVec.ofNat 64 j)

def WriteGrant (place : Placement) (s : Machine) (event : UserEvent) : Prop :=
  ∀ a w, event.write = some (a, w) → w = 8 ∧ a.toNat % w = 0 ∧
    (Span (frame (sp s)) a w ∨ Span (tick (destination s)) a w) ∧
    ∀ j < w, place.writable (a + BitVec.ofNat 64 j)

def Granted (place : Placement) (s : Machine) : Observation → Prop
  | .user event =>
    (∀ group ∈ event.fetches, ∀ j < group.2,
      (code (pc s)).Contains (group.1 + BitVec.ofNat 64 j) ∧
        place.imageView.executable (group.1 + BitVec.ofNat 64 j)) ∧
    ReadGrant place s event ∧ WriteGrant place s event ∧
    (∀ a ∈ event.kernelWrites, (entropy (destination s)).Contains a ∧ place.writable a)
  | .nested event =>
    (∀ group ∈ event.fetches, ∀ j < group.2,
      (nestedCode (pc s)).Contains (group.1 + BitVec.ofNat 64 j) ∧
        place.imageView.executable (group.1 + BitVec.ofNat 64 j)) ∧
    (∀ a w, event.read = some (a, w) → w = 8 ∧ a.toNat % w = 0 ∧
      Span (nestedFrame (sp s)) a w ∧ ∀ j < w, place.readable (a + BitVec.ofNat 64 j)) ∧
    (∀ a ∈ event.kernelWrites, (nestedFrame (sp s)).Contains a ∧ place.writable a)

/-- The trace may reveal the public clock operands, the clock syscall's
write offsets and the size of the random prefix. Random contents stay in
the caller's private output buffer and are not part of the trace. -/
structure PublicEq (a b : Machine) (c d : ClockCompletion) (r q : RandomReply) : Prop where
  entry : pc a = pc b
  stack : sp a = sp b
  output : destination a = destination b
  returnLink : link a = link b
  clock : Discv5.ShellNow.LinuxRISCV64.publicOperands c.reply =
    Discv5.ShellNow.LinuxRISCV64.publicOperands d.reply
  clockWrites : c.bytes.map Prod.fst = d.bytes.map Prod.fst
  randomWriteLength : r.bytes.length = q.bytes.length
  randomSuccess : r.full ↔ q.full

inductive OSCall where
  | clock (call : Discv5.ShellNow.LinuxRISCV64.ClockCall)
  | random (call : RandomCall)

def osCall : Observation → Option OSCall
  | .user event => event.random.map OSCall.random
  | .nested event => event.call.map OSCall.clock

def directCall : Observation → Option Address
  | .user event => event.call
  | .nested _ => none

def expectedCalls (s : Machine) (c : ClockCompletion) : List OSCall :=
  [.clock ⟨113, 1, (nestedFrame (sp s)).base⟩] ++
  (if Discv5.ShellNow.reference c.reply = 0#64 then []
    else [.random ⟨278, (entropy (destination s)).base, 32, 0⟩])

/-- Timing is scoped to the public instruction/address trace and to public
MUL and DIVU operands in the checked nested call. The cost excludes the
two synchronous Linux operations and their completion latency. -/
def modeledCost (cost : Observation → Nat) (mul div : Address → Address → Nat)
    (clock : ClockCompletion) (trace : List Observation) : Nat :=
  ((trace.filter (fun event => (osCall event).isNone)).map cost).sum +
    (match Discv5.ShellNow.LinuxRISCV64.publicOperands clock.reply with
    | none => 0
    | some (sec, nsec) => mul sec 1000 + div nsec 1000000)

def Peer (p : Placement) (s : Machine) (physical : Address) : Prop :=
  p.ordinary physical ∧ (∀ v, executable (pc s) v → p.backing v ≠ physical) ∧
    ¬Owns p (sp s) (destination s) physical

def patch (s : Machine) (physical : Address) (byte : BitVec 8) : Machine :=
  {s with mem := s.mem.insert physical.toNat byte}

def FramePreserved (p : Placement) (initial s t : Machine) : Prop :=
  ∀ a, ¬Owns p (sp initial) (destination initial) a → t.mem[a.toNat]? = s.mem[a.toNat]?

def ReferenceResult (p : Placement) (s t : Machine) (clock : ClockCompletion) (random : RandomReply) : Prop :=
  match reference clock.reply random with
  | .ok tick => t.regs.get? .x10 = some 0#64 ∧ outputRead p t (destination s) tick
  | .error status => t.regs.get? .x10 = some status

def requirements : Requirements where
  image := Discv5.ShellClock.RISCV64.Linux.image
  reference := ∀ p c r s t trace, Entry p s → Finished p c r s t trace → ReferenceResult p s t c r
  abi := ∀ p c r s t trace, Entry p s → Finished p c r s t trace →
    Kept s t ∧ Restored s t ∧ t.regs.get? .PC = some (link s)
  memorySafety := ∀ p c r s t trace, Entry p s → Finished p c r s t trace →
    (∀ event ∈ trace, Granted p s event) ∧ FramePreserved p s s t
  termination := ∀ p c r s, Entry p s → ∃ t trace, Finished p c r s t trace ∧ trace.length ≤ 49 ∧
    (∀ u other, Finished p c r s u other → t = u ∧ trace = other) ∧
    ∀ mid front, Replay p c r (pc s) (destination s) (link s) s front mid → front.length ≤ 49
  concurrency := ∀ p c r s t trace, Entry p s → Finished p c r s t trace →
    ∀ a b, Peer p s a → ∃ after, Finished p c r (patch s a b) after trace ∧
      after.regs.get? .x10 = t.regs.get? .x10 ∧ Kept t after ∧ Restored t after ∧
      (∀ value, reference c.reply r = .ok value → outputRead p after (destination s) value) ∧
      FramePreserved p s (patch t a b) after
  publicTrace := ∀ p q c d r e a b af bf ta tb, Entry p a → Entry q b → PublicEq a b c d r e →
    Finished p c r a af ta → Finished q d e b bf tb → ta = tb
  disclosure := ∀ p q c d r e a b af bf ta tb, Entry p a → Entry q b → PublicEq a b c d r e →
    Finished p c r a af ta → Finished q d e b bf tb → af.regs.get? .x10 = bf.regs.get? .x10
  timing := ∀ cost mul div p q c d r e a b af bf ta tb, Entry p a → Entry q b → PublicEq a b c d r e →
    Finished p c r a af ta → Finished q d e b bf tb →
    modeledCost cost mul div c ta = modeledCost cost mul div d tb
  effects := ∀ p c r s t trace, Entry p s → Finished p c r s t trace →
    trace.filterMap directCall = [nestedBase (pc s)] ∧ trace.filterMap osCall = expectedCalls s c ∧
      t.sailOutput = s.sailOutput ∧ t.tags = s.tags

end Discv5.ShellClock.RISCV64.Linux
