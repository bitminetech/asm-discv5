import Models.Discv5SendPacketRISCV64Replay

namespace Discv5.SendPacket.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement Access view stackPointer savedGpr)

def Protected (p : Placement) (s : Machine) (base a : Address) : Prop := TextLoan base a ∨ CanRead p s a

def Fetches (p : Placement) (base : Address) (fetches : List (Address × Nat)) : Prop :=
  ∀ g ∈ fetches, ∀ i < g.2, let a := g.1 + BitVec.ofNat 64 i
    TextLoan base a ∧ p.executable a

def Reads (p : Placement) (s : Machine) (a : Address) : Prop := CanRead p s a ∧ p.readable a

def Writes (p : Placement) (s : Machine) (a : Address) : Prop :=
  CanWrite p s a ∧ p.writable a ∧ p.ordinary (p.physical a)

def SafeWordEvents (p : Placement) (s : Machine) (base : Address) (events : List Access) : Prop :=
  ∀ e ∈ events, Fetches p base e.granules ∧
    (∀ a n, e.read = some (a, n) → ∀ i < n, Reads p s (a + BitVec.ofNat 64 i)) ∧
    (∀ a n, e.write = some (a, n) → ∀ i < n, Writes p s (a + BitVec.ofNat 64 i))

def SafeCopy (p : Placement) (s : Machine) (base : Address) (events : List Discv5.Copy.RISCV64.Access) : Prop :=
  (∀ e ∈ events, Fetches p base e.granules) ∧
  (∀ a ∈ events.filterMap Discv5.Copy.RISCV64.Access.read, Reads p s a) ∧
  (∀ a ∈ events.filterMap Discv5.Copy.RISCV64.Access.write, Writes p s a)

def SafeZero (p : Placement) (s : Machine) (base : Address) (events : List Discv5.Zero.RISCV64.Access) : Prop :=
  ∀ e ∈ events, Fetches p base e.granules ∧ ∀ a, e.write = some a → Writes p s a

def TraceGrants (p : Placement) (s : Machine) (base : Address) (trace : Transcript) : Prop :=
  SafeWordEvents p s base trace.body ∧ SafeWordEvents p s base trace.action.body ∧
  SafeZero p s base trace.action.child ∧ SafeCopy p s base trace.copy

def WordFootprint (a : Address) (e : Access) : Prop :=
  (∃ g ∈ e.granules, ∃ i < g.2, a = g.1 + BitVec.ofNat 64 i) ∨
  ∃ addr n, (e.read = some (addr, n) ∨ e.write = some (addr, n)) ∧ ∃ i < n, a = addr + BitVec.ofNat 64 i

def Footprint (trace : Transcript) (a : Address) : Prop :=
  (∃ e ∈ trace.body, WordFootprint a e) ∨ (∃ e ∈ trace.action.body, WordFootprint a e) ∨
  (∃ e ∈ trace.action.child, (∃ g ∈ e.granules, ∃ i < g.2, a = g.1 + BitVec.ofNat 64 i) ∨ e.write = some a) ∨
  (∃ e ∈ trace.copy, (∃ g ∈ e.granules, ∃ i < g.2, a = g.1 + BitVec.ofNat 64 i) ∨ e.read = some a ∨ e.write = some a)

/-- The disclosed layout includes the input/output addresses and capacity, while
the packet length and endpoint address are public. Endpoint and packet contents can vary across equivalent public inputs. -/
structure SamePublic (p q : Placement) (s u : Machine) : Prop where
  stack : stackPointer s = stackPointer u
  link : link s = link u
  scratch : Discv5.Action.RISCV64.argScratch s = Discv5.Action.RISCV64.argScratch u
  endpoint : targetPointer s = targetPointer u
  length : packetLength p s = packetLength q u
  buffer : Discv5.Action.RISCV64.buffer p s = Discv5.Action.RISCV64.buffer q u
  capacity : Discv5.Action.RISCV64.capacity p s = Discv5.Action.RISCV64.capacity q u
  used : Discv5.Action.RISCV64.used p s = Discv5.Action.RISCV64.used q u

def Agreement (p q : Placement) (s u : Machine) (base : Address) : Prop :=
  ∀ a, Protected p s base a → (view p s).byteAt a = (view q u).byteAt a

def comparableCost (body action : Access → Nat) (zero : Discv5.Zero.RISCV64.Access → Nat)
    (copy : Discv5.Copy.RISCV64.Access → Nat) (trace : Transcript) : Nat :=
  (trace.body.map body).sum + (trace.action.body.map action).sum +
    (trace.action.child.map zero).sum + (trace.copy.map copy).sum

def requirements : Requirements where
  image := image
  reference := ∀ p actual s base t trace destination padding packet, Entry p actual s base →
    Inputs p s destination padding packet → Completed base s t trace → Result p s t destination padding packet
  abi := ∀ p actual s base t trace, Entry p actual s base → Completed base s t trace →
    t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧ ∀ i < 13, savedGpr t i = savedGpr s i
  memorySafety := ∀ p actual s base t trace, Entry p actual s base → Completed base s t trace →
    TraceGrants p s base trace ∧ RAMFrame p.ordinary s t ∧ Unwritten p s t
  termination := ∀ p actual s base, Entry p actual s base → ∃ t trace, Completed base s t trace ∧
    trace.length ≤ 18000 ∧
    (∀ e ∈ trace.body, e.pc ≠ link s) ∧
    (∀ e ∈ trace.action.body, e.pc ≠ link s) ∧
    (∀ e ∈ trace.action.child, e.pc ≠ link s) ∧
    (∀ e ∈ trace.copy, e.pc ≠ link s) ∧
    ∀ u other, Completed base s u other → u = t ∧ other = trace
  concurrency :=
    (∀ p actual s base t trace, Entry p actual s base → Completed base s t trace →
      ∀ phys, (∃ a, Footprint trace a ∧ p.physical a = phys) → ∃ v, Protected p s base v ∧ p.physical v = phys) ∧
    ∀ p q e f s u base t trace destination padding packet, Entry p e s base → Entry q f u base → SamePublic p q s u →
      Agreement p q s u base → Inputs q u destination padding packet → Completed base s t trace →
      ∃ v, Completed base u v trace ∧ Result q u v destination padding packet
  publicTrace := ∀ p q e f s u base t v trace other, Entry p e s base → Entry q f u base → SamePublic p q s u →
    Completed base s t trace → Completed base u v other → trace = other
  disclosure := ∀ p q e f s u base t v trace other, Entry p e s base → Entry q f u base → SamePublic p q s u →
    Completed base s t trace → Completed base u v other → trace = other ∧ Unwritten p s t ∧ Unwritten q u v
  timing := ∀ body action zero copy p q e f s u base t v trace other, Entry p e s base → Entry q f u base → SamePublic p q s u →
    Completed base s t trace → Completed base u v other → comparableCost body action zero copy trace = comparableCost body action zero copy other
  effects := ∀ p actual s base t trace, Entry p actual s base → Completed base s t trace → Kept s t

end Discv5.SendPacket.RISCV64
