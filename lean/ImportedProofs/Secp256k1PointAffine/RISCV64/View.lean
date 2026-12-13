import ImportedProofs.Secp256k1PointAffine.RISCV64.Frame
import Proofs.P256ModPow.RISCVInvocation

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Memory)
open Crypto.Baseline (BorrowScope Region)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)

set_option linter.unusedSimpArgs false

noncomputable def scopedPerm (scope : BorrowScope) (m : Memory) (p : Addr) : Option Arm64.Perm := by
  classical
  exact if scope.protected p then some ⟨m.canRead p 1, (m.perm p).w && decide (scope.exclusive p), (m.perm p).x, false, true⟩
    else none

noncomputable def scopedView (scope : BorrowScope) (s : CPU) : CPU :=
  {s with mem := Arm64.Memory.ofFn s.mem.read8 (scopedPerm scope s.mem)}

theorem view_octets (scope : BorrowScope) (s : CPU) : OctetAgreement (scopedView scope s) s :=
  ⟨rfl, rfl, fun _ => rfl⟩

theorem view_perm (scope : BorrowScope) (s : CPU) (p : Addr) :
    (scopedView scope s).mem.perm p = scopedPerm scope s.mem p := by
  classical
  unfold scopedView scopedPerm
  by_cases h : scope.protected p
  · simp [h, Arm64.Memory.ofFn, Arm64.Memory.perm, Arm64.Perm.rwx]
  · simp [h, Arm64.Memory.ofFn, Arm64.Memory.perm]

theorem view_lazy (scope : BorrowScope) (s : CPU) (p : Addr) :
    (scopedView scope s).mem.isLazyFree p = false := by
  classical
  by_cases h : scope.protected p <;>
    simp [scopedView, scopedPerm, h, Arm64.Memory.ofFn, Arm64.Memory.isLazyFree, Arm64.Perm.rwx]

theorem view_rights (scope : BorrowScope) (s : CPU) : RightsLift (scopedView scope s).mem s.mem := by
  classical
  refine ⟨?_, ?_, ?_⟩ <;> intro p h <;>
    by_cases held : scope.protected p <;>
    simp [view_perm, scopedPerm, held, Arm64.Perm.r, Arm64.Perm.w, Arm64.Perm.x,
      Bool.and_eq_true] at h
  · exact h
  · exact Bool.and_eq_true_iff.mpr ⟨h.1.1, by simpa [Arm64.Perm.x] using h.2⟩
  · exact h

theorem view_scoped (scope : BorrowScope) (s : CPU) : ScopedPermissions scope (scopedView scope s).mem := by
  classical
  refine ⟨?_, ?_, ?_⟩ <;> intro p bit <;>
    by_cases h : scope.protected p <;>
    simp [view_perm, scopedPerm, h, Arm64.Perm.r, Arm64.Perm.w, Arm64.Perm.x,
      Bool.and_eq_true] at bit
  · exact h
  · exact h
  · exact bit.1.2

theorem view_readable {scope : BorrowScope} {s : CPU} {region : Region}
    (data : Readable s.mem region) (held : ∀ p, region.Contains p → scope.protected p) :
    Readable (scopedView scope s).mem region := by
  classical
  refine ⟨data.extent, data.aligned, ?_⟩
  intro p hit
  simp [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    view_perm, view_lazy, scopedPerm, held p hit, Arm64.Perm.r]
  simpa [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree, Arm64.Perm.r] using data.bytes p hit

theorem view_writable {scope : BorrowScope} {s : CPU} {region : Region}
    (data : Writable s.mem region) (held : ∀ p, region.Contains p → scope.exclusive p) :
    Writable (scopedView scope s).mem region := by
  classical
  refine ⟨data.extent, data.aligned, ?_⟩
  intro p hit
  have owned := held p hit
  have lock : scope.protected p := .inr owned
  have bits := (allPerm_true_iff _ (fun q => q.w && !q.x) _ _).mp (data.bytes p hit) 0 (by decide)
  simp [Arm64.Memory.canWrite, Arm64.Memory.allPerm, view_perm, scopedPerm, lock, owned,
    Arm64.Perm.w, Arm64.Perm.x]
  simpa using bits

theorem view_executable {scope : BorrowScope} {s : CPU} {a : Addr} {n : Nat}
    (exec : s.mem.canExec a n = true) (held : ∀ i < n, scope.protected (a + BitVec.ofNat 64 i)) :
    (scopedView scope s).mem.canExec a n = true := by
  classical
  apply (allPerm_true_iff _ (·.x) _ _).mpr
  intro i hi
  simpa [view_perm, scopedPerm, held i hi, Arm64.Perm.x] using
    (allPerm_true_iff _ (·.x) _ _).mp exec i hi

open Crypto.RISCV64.Linked (Images Loaded)

theorem view_loaded {Label : Type} {images : Images Label} {scope : BorrowScope} {s : CPU}
    (image : Loaded images s.mem) : Loaded images (scopedView scope s).mem := by
  classical
  refine ⟨image.bytes, ?_⟩
  intro label i inside
  let p := images.address label + BitVec.ofNat 64 i
  change (((scopedView scope s).mem.perm p).w && !((scopedView scope s).mem.perm p).x) = false
  have locked : ((s.mem.perm p).w && !(s.mem.perm p).x) = false := image.readOnly label i inside
  by_cases held : scope.protected p
  · by_cases exclusive : scope.exclusive p <;>
      simp [view_perm, scopedPerm, held, exclusive, Arm64.Perm.w, Arm64.Perm.x] at locked ⊢
    exact locked
  · simp [view_perm, scopedPerm, held]

end Discv5.Imported.Secp256k1PointAffine.RISCV64
