import Models.Discv5IPLANRISCV64Flow

namespace Discv5.IPLAN.RISCV64

open LeanRV64D
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)

/-- RV64GC user-mode endpoint classification. The C extension is enabled,
Zicfilp is inactive, and the loader and caller lease ordinary RAM for the
linked body and all endpoint reads. The 64-bit fields have ABI alignment.
The caller retains volatile scratch and publishes only the classifier bit. -/
structure Entry (place : Placement) (s : Machine) : Prop where
  boundary : LinuxBoundary place (pc s) (endpoint s) s
  image : ∀ i < imageBytes.length,
    place.mapping.byteAt (pc s + BitVec.ofNat 64 i) = imageBytes[i]!
  width : (code (pc s)).Valid
  alignment : (pc s).toNat % 4 = 0
  endpointExtent : (Region.mk (endpoint s) 32).Valid
  endpointAlignment : (endpoint s).toNat % 8 = 0
  sp : ∃ sp, s.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  initialPC : s.regs.get? .PC = some (pc s)
  pointerReg : s.regs.get? .x10 = some (endpoint s)
  linkReg : s.regs.get? .x1 = some (link s)
  familyValid : family place.mapping (endpoint s) = 4#64 ∨ family place.mapping (endpoint s) = 6#64
  returnAligned : Sail.BitVec.access (link s) 0 = 0#1
  returnOutside : ¬(code (pc s)).Contains (link s)
  returnExecutable : place.mapping.executable (link s)

def Completed (s t : Machine) (events : List Observation) : Prop :=
  Replay (pc s) (link s) s events t ∧ t.regs.get? .PC = some (link s)

def Granted (place : Placement) (s : Machine) (event : Observation) : Prop :=
  (∀ f ∈ event.fetches, ∀ i < f.2,
    (code (pc s)).Contains (f.1 + BitVec.ofNat 64 i) ∧
      place.mapping.executable (f.1 + BitVec.ofNat 64 i)) ∧
  (∀ a w, event.read = some (a, w) → (w = 1 ∨ w = 8) ∧
    (w = 8 → a.toNat % 8 = 0) ∧
    ∀ i < w, (input (endpoint s)).Contains (a + BitVec.ofNat 64 i) ∧
      place.mapping.readable (a + BitVec.ofNat 64 i))

/-- Peer writes are ordinary physical RAM updates disjoint from all leased
physical bytes and the OS translation metadata frame. -/
def Peer (place : Placement) (s : Machine) (a : Address) : Prop :=
  place.ordinary a ∧ ∀ v, leased (endpoint s) (pc s) v → place.backing v ≠ a

def patch (s : Machine) (a : Address) (b : BitVec 8) : Machine :=
  {s with mem := s.mem.insert a.toNat b}

structure PublicEq (a b : Machine) (left right : Placement) : Prop where
  pc : pc a = pc b
  link : link a = link b
  pointer : endpoint a = endpoint b
  family : family left.mapping (endpoint a) = family right.mapping (endpoint b)
  address : address left.mapping (endpoint a) = address right.mapping (endpoint b)

/-- The target timing claim uses a fixed public machine and ordinary-memory
latency context. The selected integer instructions, virtual address events
and all operands affecting control flow are public. The deployment profile
attests that inaccessible code, data and mapping contents cannot add
observable latency beyond those events in that context. -/
def time (cost : Observation → Nat) (events : List Observation) : Nat :=
  (events.map cost).sum

def requirements : Requirements where
  image := Image.riscv64
  reference := ∀ place s t events, Entry place s → Completed s t events →
    t.regs.get? .x10 = some (reference (family place.mapping (endpoint s)) (address place.mapping (endpoint s)))
  abi := ∀ place s t events, Entry place s → Completed s t events →
    Kept s t ∧ t.regs.get? .PC = some (link s)
  memorySafety := ∀ place s t events, Entry place s → Completed s t events →
    (∀ event ∈ events, Granted place s event) ∧ t.mem = s.mem
  termination := ∀ place s, Entry place s → ∃ t events, Completed s t events ∧ events.length ≤ 33 ∧
    (∀ other trace, Completed s other trace → other = t ∧ trace = events) ∧
    ∀ mid steps, Replay (pc s) (link s) s steps mid → steps.length ≤ 33
  concurrency := ∀ place s t events, Entry place s → Completed s t events →
    ∀ a b, Peer place s a → ∀ mid before after,
      Replay (pc s) (link s) s before mid →
      Replay (pc s) (link s) mid after t → events = before ++ after →
      Replay (pc s) (link s) (patch mid a b) after (patch t a b)
  publicTrace := ∀ left right a b af bf ta tb, Entry left a → Entry right b → PublicEq a b left right →
    Completed a af ta → Completed b bf tb → ta = tb ∧ af.regs.get? .PC = bf.regs.get? .PC
  disclosure := ∀ left right a b af bf ta tb, Entry left a → Entry right b → PublicEq a b left right →
    Completed a af ta → Completed b bf tb → af.regs.get? .x10 = bf.regs.get? .x10
  timing := ∀ cost left right a b af bf ta tb, Entry left a → Entry right b → PublicEq a b left right →
    Completed a af ta → Completed b bf tb → time cost ta = time cost tb
  effects := ∀ place s t events, Entry place s → Completed s t events →
    Kept s t ∧ t.mem = s.mem ∧ ∀ event ∈ events, Granted place s event

end Discv5.IPLAN.RISCV64
