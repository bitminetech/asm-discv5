import Models.Discv5LocalRecordRISCV64Replay

namespace Discv5.LocalRecord.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement Access view stackPointer savedGpr patchWord)
open EthLib.Networking.Enr

def stackPhysical (p : Placement) (s : Machine) (physical : Address) : Prop :=
  ∃ a, (stack s).Contains a ∧ p.physical a = physical

def payloadPhysical (p : Placement) (s : Machine) (physical : Address) : Prop :=
  ∃ a, (payload p s).Contains a ∧ p.physical a = physical

def publishedHeader (p : Placement) (s : Machine) : Machine :=
  patchWord (patchWord s (p.physical (bufferRoot s + 8#64)) 24) (p.physical (bufferRoot s + 16#64)) (lengthWord p s)

def ResultFor (p : Placement) (s t : Machine) (expected : Option (List (BitVec 8))) : Prop :=
  match expected with
  | none => t.regs.get? .x10 = some 1 ∧
      ∀ a, ¬stackPhysical p s a → t.mem[a.toNat]? = s.mem[a.toNat]?
  | some bytes => t.regs.get? .x10 = some 0 ∧
      Discv5.Copy.RISCV64.inputBytes (copyPlacement p) t (originSize p s) (payload p s).base = bytes ∧
      ∀ a, ¬stackPhysical p s a → ¬payloadPhysical p s a → t.mem[a.toNat]? = (publishedHeader p s).mem[a.toNat]?

def Result (p : Placement) (s t : Machine) : Prop :=
  ResultFor p s t (copyRecord (bufferSize p s) (sourceBytes p s)) ∧
  ∀ record : Enr, Encodes p s record → ResultFor p s t (ethlibRecord (bufferSize p s) record)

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

def TraceGrants (p : Placement) (s : Machine) (base : Address) (trace : Transcript) : Prop :=
  SafeWordEvents p s base trace.body ∧ SafeCopy p s base trace.copy

def WordFootprint (a : Address) (e : Access) : Prop :=
  (∃ g ∈ e.granules, ∃ i < g.2, a = g.1 + BitVec.ofNat 64 i) ∨
  ∃ addr n, (e.read = some (addr, n) ∨ e.write = some (addr, n)) ∧ ∃ i < n, a = addr + BitVec.ofNat 64 i

def Footprint (trace : Transcript) (a : Address) : Prop :=
  (∃ e ∈ trace.body, WordFootprint a e) ∨
  (∃ e ∈ trace.copy, (∃ g ∈ e.granules, ∃ i < g.2, a = g.1 + BitVec.ofNat 64 i) ∨ e.read = some a ∨ e.write = some a)

structure SamePublic (p q : Placement) (s u : Machine) : Prop where
  stack : stackPointer s = stackPointer u
  returnPC : link s = link u
  state : stateRoot s = stateRoot u
  buffer : bufferRoot s = bufferRoot u
  capacity : bufferSize p s = bufferSize q u
  length : originSize p s = originSize q u

def Agreement (p q : Placement) (s u : Machine) (base : Address) : Prop :=
  ∀ a, Protected p s base a → (view p s).byteAt a = (view q u).byteAt a

/-- Cost is parameterized by the disclosed instruction and address events in
the ordinary-RAM profile. Record contents do not influence the trace. -/
def cost (body : Access → Nat) (copy : Discv5.Copy.RISCV64.Access → Nat) (trace : Transcript) : Nat :=
  (trace.body.map body).sum + (trace.copy.map copy).sum

def Unwritten (p : Placement) (s t : Machine) : Prop :=
  ∀ a, ¬OwnsPhysical p s a → t.mem[a.toNat]? = s.mem[a.toNat]?

def requirements : Requirements where
  image := image
  reference := ∀ p s base t trace, Entry p s base → Completed base s t trace → Result p s t
  abi := ∀ p s base t trace, Entry p s base → Completed base s t trace →
    t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧ ∀ i < 13, savedGpr t i = savedGpr s i
  memorySafety := ∀ p s base t trace, Entry p s base → Completed base s t trace →
    TraceGrants p s base trace ∧ RAMFrame p.ordinary s t ∧ Unwritten p s t
  termination := ∀ p s base, Entry p s base → ∃ t trace, Completed base s t trace ∧
    trace.length ≤ 2150 ∧
    (∀ e ∈ trace.body, e.pc ≠ link s) ∧ (∀ e ∈ trace.copy, e.pc ≠ link s) ∧
    ∀ u other, Completed base s u other → u = t ∧ other = trace
  concurrency :=
    (∀ p s base t trace, Entry p s base → Completed base s t trace →
      ∀ phys, (∃ a, Footprint trace a ∧ p.physical a = phys) → ∃ v, Protected p s base v ∧ p.physical v = phys) ∧
    ∀ p q s u base t trace, Entry p s base → Entry q u base → SamePublic p q s u →
      Agreement p q s u base → Completed base s t trace → ∃ v, Completed base u v trace ∧ Result q u v
  publicTrace := ∀ p q s u base t v trace other, Entry p s base → Entry q u base → SamePublic p q s u →
    Completed base s t trace → Completed base u v other → trace = other
  disclosure := ∀ p q s u base t v trace other, Entry p s base → Entry q u base → SamePublic p q s u →
    Completed base s t trace → Completed base u v other → trace = other ∧ Unwritten p s t ∧ Unwritten q u v
  timing := ∀ body copy p q s u base t v trace other, Entry p s base → Entry q u base → SamePublic p q s u →
    Completed base s t trace → Completed base u v other → cost body copy trace = cost body copy other
  effects := ∀ p s base t trace, Entry p s base → Completed base s t trace → Kept s t

end Discv5.LocalRecord.RISCV64
