import Proofs.Discv5NodeRemoveARM64

namespace Discv5.Model.NodeRemove.ARM64
open Arm64 Discv5.Baseline

theorem write8_cell_other (m : Memory) (a p : Address) (v : BitVec 8) (different : p ≠ a) :
    (m.write8 a v).cells p = m.cells p := by
  simp [Memory.write8, different]

theorem write64_cell_other (m : Memory) (a p : Address) (v : BitVec 64)
    (different : ∀ j, j < 8 → p ≠ a + BitVec.ofNat 64 j) :
    (m.write64 a v).cells p = m.cells p := by
  unfold Memory.write64
  rw [write8_cell_other _ _ _ _ (different 7 (by decide)),
    write8_cell_other _ _ _ _ (different 6 (by decide)),
    write8_cell_other _ _ _ _ (different 5 (by decide)),
    write8_cell_other _ _ _ _ (different 4 (by decide)),
    write8_cell_other _ _ _ _ (different 3 (by decide)),
    write8_cell_other _ _ _ _ (different 2 (by decide)),
    write8_cell_other _ _ _ _ (different 1 (by decide)),
    write8_cell_other _ _ _ _ (different 0 (by decide))]

end Discv5.Model.NodeRemove.ARM64
