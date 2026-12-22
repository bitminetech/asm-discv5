import ImportedProofs.Secp256k1Sign.StepBuffer
import Proofs.Borrow

namespace Discv5.Step

open Crypto.Baseline (BorrowScope AccessEvent CallAccess EnvironmentAccess DataRace borrow_accesses_race_free)

def SpanLoan (scope : BorrowScope) (write : Bool) (addr : Word) (n : Nat) :=
  ∀ k < n, if write then scope.exclusive (addr + BitVec.ofNat 64 k)
    else scope.protected (addr + BitVec.ofNat 64 k)

variable {scope : BorrowScope} {w : Bool} {addr q : Word} {n : Nat}

theorem SpanLoan.slice (h : SpanLoan scope w addr n) (k : Nat) (fit : k+8 ≤ n) :
    SpanLoan scope w (addr + BitVec.ofNat 64 k) 8 := by
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h _ (by omega)

theorem SpanLoan.read (h : SpanLoan scope true addr n) : SpanLoan scope false addr n :=
  fun k hk => Or.inr (h k hk)

theorem SpanLoan.at_address (h : SpanLoan scope w addr n) {k : Nat} (fit : k+8 ≤ n)
    (eq : q = addr + BitVec.ofNat 64 k) : SpanLoan scope w q 8 :=
  eq.symm ▸ h.slice k fit

structure Transfer where
  write : Bool
  address : Word

def Transfer.event (x : Transfer) : AccessEvent :=
  let atByte (q : Word) := ∃ k < 8, q = x.address + BitVec.ofNat 64 k
  ⟨fun q => x.write = false ∧ atByte q,fun q => x.write = true ∧ atByte q,
    fun _ => False,fun _ => False⟩

theorem Transfer.allowed (x : Transfer) (h : SpanLoan scope x.write x.address 8) :
    CallAccess scope x.event := by
  refine ⟨?_,?_,fun _ no => no,fun _ no => no⟩
  · rintro _ ⟨read,k,fit,rfl⟩
    rw [read] at h
    exact h k fit
  · rintro _ ⟨write,k,fit,rfl⟩
    rw [write] at h
    exact h k fit

theorem Transfer.no_race (x : Transfer) (h : SpanLoan scope x.write x.address 8)
    (peer : AccessEvent) (other : EnvironmentAccess scope peer) :
    ¬DataRace x.event peer :=
  borrow_accesses_race_free _ _ _ (x.allowed h) other

end Discv5.Step
