import Proofs.Discv5NodeRemoveARM64Step
import Proofs.Discv5StoreBEARM64Contract

namespace Discv5.Model.NodeRemove.ARM64
open Arm64
open Discv5.Baseline (Address)

theorem write8_read8_other (m : Memory) (a p : Address) (v : BitVec 8) (different : p ≠ a) :
    (m.write8 a v).read8 p = m.read8 p := by
  unfold Memory.read8
  rw [write8_cell_other _ _ _ _ different]

theorem write8_read8_same (m : Memory) (a : Address) (v : BitVec 8) :
    (m.write8 a v).read8 a = v := by
  simp [Memory.read8, Memory.write8]

theorem write8_read32_other (m : Memory) (a p : Address) (v : BitVec 8)
    (different : ∀ j, j < 4 → p + BitVec.ofNat 64 j ≠ a) :
    (m.write8 a v).read32 p = m.read32 p := by
  simp only [Memory.read32]
  rw [write8_read8_other _ _ _ _ (different 0 (by decide)),
    write8_read8_other _ _ _ _ (different 1 (by decide)),
    write8_read8_other _ _ _ _ (different 2 (by decide)),
    write8_read8_other _ _ _ _ (different 3 (by decide))]

theorem write8_read64_other (m : Memory) (a p : Address) (v : BitVec 8)
    (different : ∀ j, j < 8 → p + BitVec.ofNat 64 j ≠ a) :
    (m.write8 a v).read64 p = m.read64 p := by
  simp only [Memory.read64]
  rw [write8_read8_other _ _ _ _ (different 0 (by decide)),
    write8_read8_other _ _ _ _ (different 1 (by decide)),
    write8_read8_other _ _ _ _ (different 2 (by decide)),
    write8_read8_other _ _ _ _ (different 3 (by decide)),
    write8_read8_other _ _ _ _ (different 4 (by decide)),
    write8_read8_other _ _ _ _ (different 5 (by decide)),
    write8_read8_other _ _ _ _ (different 6 (by decide)),
    write8_read8_other _ _ _ _ (different 7 (by decide))]

theorem write8_allPerm (m : Memory) (a p : Address) (v : BitVec 8)
    (perm : Option Perm → Bool) (n : Nat) :
    (m.write8 a v).allPerm perm p n = m.allPerm perm p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm, Discv5.StoreBE.ARM64.write8_perm, ih]

theorem write8_canWrite (m : Memory) (a p : Address) (v : BitVec 8) (n : Nat) :
    (m.write8 a v).canWrite p n = m.canWrite p n :=
  write8_allPerm m a p v _ n

theorem write8_canRead (m : Memory) (a p : Address) (v : BitVec 8) (n : Nat)
    (granted : m.canRead p n = true) : (m.write8 a v).canRead p n = true := by
  have lazyClean : (m.write8 a v).isLazyFree a = false := by
    simp only [Memory.isLazyFree, Memory.write8]
    cases m.rawPerm a <;> rfl
  have noLazyFree (p : Address) (h : m.isLazyFree p = false) :
      (m.write8 a v).isLazyFree p = false := by
    by_cases eq : p = a
    · exact eq ▸ lazyClean
    · unfold Memory.isLazyFree at *
      simpa only [write8_cell_other _ _ _ _ eq] using h
  have preserve (p : Address) (n : Nat) (h : m.allNoLazyFree p n = true) :
      (m.write8 a v).allNoLazyFree p n = true := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      rw [Memory.allNoLazyFree] at h
      have pieces := Bool.and_eq_true_iff.mp h
      rw [Memory.allNoLazyFree]
      simp [noLazyFree p (by simpa using pieces.1), ih _ pieces.2]
  rw [Memory.canRead, write8_allPerm]
  unfold Memory.canRead at granted
  obtain ⟨read, stable⟩ := Bool.and_eq_true_iff.mp granted
  exact Bool.and_eq_true_iff.mpr ⟨read, preserve p n stable⟩

theorem write8_loaded {base a : Address} {m : Memory} {v : BitVec 8}
    (image : ImageLoaded base m)
    (different : ∀ site : Fin 32, ∀ j, j < 4 → sitePC base site + BitVec.ofNat 64 j ≠ a) :
    ImageLoaded base (m.write8 a v) := by
  intro site
  obtain ⟨aligned, executable, bytes⟩ := image site
  exact ⟨aligned, (write8_allPerm m a _ v _ 4).trans executable,
    (write8_read32_other m a _ v (different site)).trans bytes⟩


theorem write64_loaded {base a : Address} {m : Memory} {v : BitVec 64}
    (image : ImageLoaded base m)
    (different : ∀ site : Fin 32, ∀ i, i < 4 → ∀ j, j < 8 →
      sitePC base site + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j) :
    ImageLoaded base (m.write64 a v) := by
  unfold Memory.write64
  apply write8_loaded (different := fun site i hi => different site i hi 7 (by decide))
  apply write8_loaded (different := fun site i hi => different site i hi 6 (by decide))
  apply write8_loaded (different := fun site i hi => different site i hi 5 (by decide))
  apply write8_loaded (different := fun site i hi => different site i hi 4 (by decide))
  apply write8_loaded (different := fun site i hi => different site i hi 3 (by decide))
  apply write8_loaded (different := fun site i hi => different site i hi 2 (by decide))
  apply write8_loaded (different := fun site i hi => different site i hi 1 (by decide))
  exact write8_loaded image (fun site i hi => different site i hi 0 (by decide))

end Discv5.Model.NodeRemove.ARM64
