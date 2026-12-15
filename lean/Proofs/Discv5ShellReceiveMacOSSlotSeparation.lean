import Proofs.Discv5ShellReceiveMacOSSharedSlots

namespace Discv5.ShellReceive.MacOS

open Discv5.Baseline

namespace Imports

/-- Disjoint byte ranges in the linked image remain disjoint after the
same 64-bit slide, including a slide across the end of the address space. -/
def ApartFromWord (p : Address) (n : Nat) (q : Address) :=
  (p.toNat+n ≤ q.toNat ∧ q.toNat+8 ≤ 2^64) ∨
  (q.toNat+8 ≤ p.toNat ∧ p.toNat+n ≤ 2^64)

instance (p q : Address) (n : Nat) : Decidable (ApartFromWord p n q) := by
  unfold ApartFromWord
  infer_instance

theorem ApartFromWord.shift {p q : Address} {n : Nat} (sep : ApartFromWord p n q)
    (slide : Address) (j : Nat) (hj : j < n) (k : Nat) (hk : k < 8) :
    p + slide + BitVec.ofNat 64 j ≠ q + slide + BitVec.ofNat 64 k := by
  intro eq
  rw [BitVec.add_comm p slide,BitVec.add_comm q slide,BitVec.add_assoc,
    BitVec.add_assoc,BitVec.add_right_inj] at eq
  have bytes := congrArg BitVec.toNat eq
  unfold ApartFromWord at sep
  rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j < 2^64 by omega),Nat.mod_eq_of_lt (show k < 2^64 by omega),
    Nat.mod_eq_of_lt (show p.toNat + j < 2^64 by omega),
    Nat.mod_eq_of_lt (show q.toNat + k < 2^64 by omega)] at bytes
  omega

theorem ApartFromWord.offset {p q : Address} {n : Nat} (sep : ApartFromWord p n q)
    (slide : Address) (off len : Nat) (fit : off+len ≤ n) (j : Nat) (hj : j < len)
    (k : Nat) (hk : k < 8) :
    p + slide + BitVec.ofNat 64 off + BitVec.ofNat 64 j ≠ q + slide + BitVec.ofNat 64 k := by
  rw [BitVec.add_assoc (p+slide),← BitVec.ofNat_add]
  exact sep.shift slide _ (by omega) k hk

end Imports

end Discv5.ShellReceive.MacOS
