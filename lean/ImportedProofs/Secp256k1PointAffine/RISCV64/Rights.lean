import ImportedProofs.Secp256k1PointAffine.RISCV64.Octets
import Proofs.P256ModPow.RISCVCopyAccess

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Memory Access)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.P256.ModPow.RISCV64 (allowed_after)

structure RightsLift (thin live : Memory) : Prop where
  execute : ∀ p, (thin.perm p).x = true → (live.perm p).x = true
  write : ∀ p, ((thin.perm p).w && !(thin.perm p).x) = true →
    ((live.perm p).w && !(live.perm p).x) = true
  read : ∀ p, (thin.perm p).r = true → live.canRead p 1 = true

private theorem no_lazy_of_points (m : Memory) (a : Addr) (n : Nat)
    (h : ∀ i < n, m.isLazyFree (a + BitVec.ofNat 64 i) = false) : m.allNoLazyFree a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨by simpa using h 0 (by omega), ih _ ?_⟩
    intro i fit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h (1 + i) (by omega)

private theorem point_read (m : Memory) (p : Addr) :
    m.canRead p 1 = true ↔ (m.perm p).r = true ∧ m.isLazyFree p = false := by
  simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree]

theorem RightsLift.permitted {thin live : Memory} (lift : RightsLift thin live) (a : Access)
    (h : a.permitted thin = true) : a.permitted live = true := by
  cases a with
  | fetch p n =>
    simp only [Access.permitted, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, (allPerm_true_iff _ _ _ _).mpr ?_⟩
    intro i hi
    exact lift.execute _ ((allPerm_true_iff _ _ _ _).mp h.2 i hi)
  | write p w =>
    simp only [Access.permitted, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, (allPerm_true_iff _ _ _ _).mpr ?_⟩
    intro i hi
    exact lift.write _ ((allPerm_true_iff _ _ _ _).mp h.2 i hi)
  | read p w =>
    simp only [Access.permitted, Bool.and_eq_true, Arm64.Memory.canRead] at h ⊢
    have bytes (i : Nat) (hi : i < w.bytes) := (point_read _ _).mp
      (lift.read _ ((allPerm_true_iff _ _ _ _).mp h.2.1 i hi))
    exact ⟨h.1, (allPerm_true_iff _ _ _ _).mpr (fun i hi => (bytes i hi).1),
      no_lazy_of_points _ _ _ (fun i hi => (bytes i hi).2)⟩

theorem RightsLift.step {s t : CPU} (lift : RightsLift s.mem t.mem) (op : Op) :
    RightsLift (op.step s).mem (op.step t).mem := by
  refine ⟨?_, ?_, ?_⟩
  · intro p exec
    rw [op.permissions] at exec ⊢
    exact lift.execute p exec
  · intro p write
    rw [op.permissions] at write ⊢
    exact lift.write p write
  · intro p read
    rw [op.permissions] at read
    have before := lift.read p read
    have allowed : (Access.read p .byte).permitted t.mem = true := by
      simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using before
    have next := allowed_after op t _ allowed
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using next

end Discv5.Imported.Secp256k1PointAffine.RISCV64
