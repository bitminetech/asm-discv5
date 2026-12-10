import Proofs.Discv5SessionPutARM64CopiesReturn
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem read_bytes_cells {m n : Memory} (a : Address) (count : Nat)
    (same : ∀ i < count, n.cells (a + BitVec.ofNat 64 i) = m.cells (a + BitVec.ofNat 64 i)) :
    Discv5.Copy.ARM64.readBytes n a count = Discv5.Copy.ARM64.readBytes m a count := by
  induction count generalizing a with
  | zero => rfl
  | succ count ih =>
    have first := same 0 (by omega)
    have tail : ∀ i < count, n.cells ((a+1#64)+BitVec.ofNat 64 i) = m.cells ((a+1#64)+BitVec.ofNat 64 i) := by
      intro i hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact same (1+i) (by omega)
    simp only [BitVec.add_zero] at first
    simp only [Discv5.Copy.ARM64.readBytes, Memory.read8, first]
    exact congrArg (List.cons _) (ih (a+1#64) tail)

theorem second_copy_preserves_first {m n : Memory} (first second : Address) (width : Nat)
    (frame : ∀ a, ¬Discv5.Copy.ARM64.Within second 32 a → n.cells a = m.cells a)
    (apart : ∀ i < width, ¬Discv5.Copy.ARM64.Within second 32 (first + BitVec.ofNat 64 i)) :
    Discv5.Copy.ARM64.readBytes n first width = Discv5.Copy.ARM64.readBytes m first width := by
  apply read_bytes_cells
  intro i hi
  exact frame _ (apart i hi)

theorem adjacent_copy_apart (slot : Address) :
    ∀ i < 32, ¬Discv5.Copy.ARM64.Within (slot+32#64) 32 (slot + BitVec.ofNat 64 i) := by
  intro i hi ⟨j,hj,eq⟩
  have ij : (BitVec.ofNat 64 i).toNat = i := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64)]
  have jj : (BitVec.ofNat 64 j).toNat = j := by simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : j < 2^64)]
  bv_omega
end Discv5.SessionPut.ARM64
