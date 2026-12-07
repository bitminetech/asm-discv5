import Models.Discv5CandidateFindRISCV64Replay

namespace Discv5.CandidateFind.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement savedGpr view)
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Reference.CandidateFind

def Completed (base : Address) (s t : Machine) (trace : List Event) : Prop :=
  Replay base (link s) s trace t ∧ t.regs.get? .PC = some (link s)

def Returned (p : Placement) (s t : Machine) : Prop :=
  t.regs.get? .x10 = some (result (lookup s) (request p s) (slotData p s) (count p s))

def OwnsSpill (p : Placement) (s : Machine) (physical : Address) : Prop :=
  ∃ a, (stack s).Contains a ∧ physical = p.physical a

def OutsideSpill (p : Placement) (s t : Machine) : Prop :=
  ∀ a, ¬ OwnsSpill p s a → t.mem[a.toNat]? = s.mem[a.toNat]?

def ABIFrame (s t : Machine) : Prop :=
  t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
  (∀ i < 13, savedGpr t i = savedGpr s i) ∧ Kept s t

/-- Candidate IDs identify public network peers. Lookup count, query and
candidate IDs, addressing, and the continuation are public. The caller lends
a private stack frame and stable ordinary RAM backing the immutable inputs. -/
def PublicEq (p q : Placement) (s t : Machine) : Prop :=
  stackPointer s = stackPointer t ∧ lookup s = lookup t ∧ needle s = needle t ∧
    count p s = count q t ∧ link s = link t ∧
    (∀ k < 32, request p s k = request q t k) ∧
    ∀ i < count p s, ∀ k < 32, slotData p s i k = slotData q t i k

def Protected (base : Address) (s : Machine) (addr : Address) : Prop :=
  InputCode base addr ∨ InputData s addr ∨ (stack s).Contains addr

def LoanAgreement (p q : Placement) (base : Address) (s t : Machine) : Prop :=
  ∀ a, Protected base s a → (view p s).byteAt a = (view q t).byteAt a

def FetchGrant (p : Placement) (code : Region) (items : List (Address × Nat)) : Prop :=
  ∀ fetch ∈ items, ∀ j < fetch.2,
    code.Contains (fetch.1 + BitVec.ofNat 64 j) ∧ p.executable (fetch.1 + BitVec.ofNat 64 j)

def Granted (p : Placement) (base : Address) (s : Machine) : Event → Prop
  | .caller e =>
    (callerCode base).Contains e.pc ∧ FetchGrant p (callerCode base) e.granules ∧
    (∀ a n, e.read = some (a, n) → n = 8 ∧ (Span (stack s) a n ∨ Span (tableLoan s) a n) ∧
      ∀ i < n, p.readable (a + BitVec.ofNat 64 i)) ∧
    (∀ a n, e.write = some (a, n) → n = 8 ∧ Span (stack s) a n ∧
      ∀ i < n, p.writable (a + BitVec.ofNat 64 i))
  | .child e => FetchGrant p (calleeCode base) e.fetches ∧
    ∀ a, e.data = some a → InputData s a ∧ p.readable a

def bound : Nat := 17 + capacity * 305 + 3 + 15

/-- The target charges for native sites and ordinary RAM accesses observable
in the retired trace. Candidate-index multiplication takes a public operand.
Physical timing assumes platform conformance, public initial cache and branch
predictor state and public scheduling. Speculative and asynchronous effects
are outside the architectural trace. -/
def cost (model : Event → Nat) (trace : List Event) : Nat := (trace.map model).sum

def requirements : Discv5.Baseline.Requirements where
  image := Image.riscv64Bytes
  reference := ∀ p s base t trace, Entry p s base → Completed base s t trace → Returned p s t
  abi := ∀ p s base t trace, Entry p s base → Completed base s t trace → ABIFrame s t
  memorySafety := ∀ p s base t trace, Entry p s base → Completed base s t trace →
    (∀ e ∈ trace, Granted p base s e) ∧ OutsideSpill p s t
  termination := ∀ p s base, Entry p s base →
    (∃ t trace, Completed base s t trace ∧ trace.length ≤ bound) ∧
    (∀ t trace, Replay base (link s) s trace t → trace.length ≤ bound)
  concurrency := ∀ p q s u base t trace, Entry p s base → Entry q u base → PublicEq p q s u →
    LoanAgreement p q base s u → Completed base s t trace →
      ∃ v, Completed base u v trace ∧ Returned q u v ∧ OutsideSpill q u v
  publicTrace := ∀ p q s u base t v at₁ bt₁, Entry p s base → Entry q u base → PublicEq p q s u →
    Completed base s t at₁ → Completed base u v bt₁ → at₁ = bt₁
  disclosure := ∀ p q s u base t v at₁ bt₁, Entry p s base → Entry q u base → PublicEq p q s u →
    Completed base s t at₁ → Completed base u v bt₁ →
      at₁ = bt₁ ∧ t.regs.get? .PC = v.regs.get? .PC ∧ t.regs.get? .x10 = v.regs.get? .x10 ∧
      OutsideSpill p s t ∧ OutsideSpill q u v
  timing := ∀ model p q s u base t v at₁ bt₁, Entry p s base → Entry q u base → PublicEq p q s u →
    Completed base s t at₁ → Completed base u v bt₁ → cost model at₁ = cost model bt₁
  effects := ∀ p s base t trace, Entry p s base → Completed base s t trace → Kept s t ∧ OutsideSpill p s t

end Discv5.CandidateFind.RISCV64
