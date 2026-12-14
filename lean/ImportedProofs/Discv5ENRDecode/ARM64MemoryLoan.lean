import ImportedProofs.Discv5ENRDecode.ARM64ScalarAccess
import Proofs.SHA512Blocks.ARM64PermissionLocality

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

/-- The private view may omit permissions and forget previous scratch,
    output and stack bytes. A read of a forgotten byte must be preceded
    by an initializing store. Instruction fetches always agree. -/
structure MemoryLoan (scope : BorrowScope) (view actual : Memory) : Prop where
  readable : ∀ p, scope.protected p → (view.perm p).r = true → (actual.perm p).r = true
  writable : ∀ p, scope.protected p → ((view.perm p).w && !(view.perm p).x) = true →
    ((actual.perm p).w && !(actual.perm p).x) = true
  executable : ∀ p, scope.protected p → (view.perm p).x = true →
    (actual.perm p).x = true ∧ view.read8 p = actual.read8 p
  initialized : ∀ p, scope.protected p → view.isLazyFree p = false →
    actual.isLazyFree p = false ∧ view.read8 p = actual.read8 p

variable {scope : BorrowScope} {m n : Memory}

theorem MemoryLoan.peer (loan : MemoryLoan scope m n) {t : Memory}
    (same : SameCellsOn scope.protected n t) : MemoryLoan scope m t := by
  constructor
  · intro p h
    unfold Memory.perm
    rw [← same p h]
    exact loan.readable p h
  · intro p h
    unfold Memory.perm
    rw [← same p h]
    exact loan.writable p h
  · intro p h
    unfold Memory.perm Memory.read8
    rw [← same p h]
    exact loan.executable p h
  · intro p h
    unfold Memory.isLazyFree Memory.read8
    rw [← same p h]
    exact loan.initialized p h

private theorem storePerm (mem : Memory) (a p : BitVec 64) (b : BitVec 8) :
    (mem.write8 a b).perm p = mem.perm p := by
  by_cases h : p = a
  · subst p
    simp only [Memory.perm, Memory.write8, Memory.rawPerm]
    cases mem.cells a with
    | none => rfl
    | some pair => obtain ⟨opt, _⟩ := pair; cases opt <;> rfl
  · simp [Memory.perm, Memory.write8, h]

theorem MemoryLoan.write8 (loan : MemoryLoan scope m n) (a : BitVec 64) (b : BitVec 8) :
    MemoryLoan scope (m.write8 a b) (n.write8 a b) := by
  constructor
  · simpa only [storePerm] using loan.readable
  · simpa only [storePerm] using loan.writable
  · intro p h
    rw [storePerm, storePerm]
    intro x
    refine ⟨(loan.executable p h x).1, ?_⟩
    by_cases eq : p = a
    · simp [Memory.read8, Memory.write8, eq]
    · simpa only [Memory.read8, Memory.write8, if_neg eq] using (loan.executable p h x).2
  · intro p h
    by_cases eq : p = a
    · subst p
      rw [write8_lazy, write8_lazy]
      simp [Memory.read8, Memory.write8]
    · simpa only [Memory.isLazyFree, Memory.read8, Memory.write8, if_neg eq] using loan.initialized p h

theorem MemoryLoan.writeSized (loan : MemoryLoan scope m n) (z : MemWidth) (a val : BitVec 64) :
    MemoryLoan scope (m.writeSized z a val) (n.writeSized z a val) := by
  cases z <;> simp only [Memory.writeSized, Memory.write16, Memory.write32, Memory.write64]
  all_goals repeat' apply MemoryLoan.write8
  all_goals exact loan

theorem allReady (mem : Memory) (a : BitVec 64) (size : Nat) :
    mem.allNoLazyFree a size = true ↔ ∀ i < size, mem.isLazyFree (a + BitVec.ofNat 64 i) = false := by
  induction size generalizing a with
  | zero => simp [Memory.allNoLazyFree]
  | succ size ih =>
    rw [Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true', ih]
    have addr (i : Nat) : a + BitVec.ofNat 64 (i + 1) = a + 1#64 + BitVec.ofNat 64 i := by
      rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 i), BitVec.add_assoc]
    constructor
    · rintro ⟨first, rest⟩ (_ | i) h
      · simpa using first
      · rw [addr]
        exact rest i (by omega)
    · intro all
      refine ⟨by simpa using all 0 (by omega), fun i h => ?_⟩
      rw [← addr]
      exact all (i + 1) (by omega)

theorem MemoryLoan.allowed (loan : MemoryLoan scope m n)
    (rules : ScopedPermissions scope m) {a : DataAccess} (grant : a.Allowed m) : a.Allowed n := by
  cases store : a.write with
  | false =>
    simp only [DataAccess.Allowed, store, Bool.false_eq_true, if_false, Memory.canRead, Bool.and_eq_true,
      allPerm_true_iff, allReady] at grant ⊢
    exact ⟨fun i h => loan.readable _ (rules.read _ (grant.1 i h)) (grant.1 i h),
      fun i h => (loan.initialized _ (rules.read _ (grant.1 i h)) (grant.2 i h)).1⟩
  | true =>
    simp only [DataAccess.Allowed, store, if_true, Memory.canWrite, allPerm_true_iff] at grant ⊢
    exact fun i h => loan.writable _ (.inr (rules.write _ (grant i h))) (grant i h)

end Discv5.ENRDecode.ARM64
