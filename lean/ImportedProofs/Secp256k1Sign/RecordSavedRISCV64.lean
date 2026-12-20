import ImportedProofs.Secp256k1Sign.RecordStartRISCV64
import ImportedProofs.Discv5ReseedRISCV64.Slots
import ImportedProofs.Discv5ReseedRISCV64.MemoryFrame

namespace Discv5.RecordBuild.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (wordFold read_wordFold store_outside)
open Crypto.ARM64.Imported (address_reconstruct)

def saveLocations : List (Reg × Nat) :=
  savedRegs.map fun (reg, i) => (reg, i * 8)

theorem saved_slot (s : CPU) (slot : Reg × Nat) (included : slot ∈ saveLocations) :
    (openedState s).mem.read64 (frameSP s + BitVec.ofNat 64 slot.2) = s.reg slot.1 := by
  rw [(entry_effect s).memory]
  change (saveLocations.foldl (wordFold (frameSP s) s.reg) s.mem).read64
    (frameSP s + BitVec.ofNat 64 slot.2) = s.reg slot.1
  apply read_wordFold _ _ _ _ _ included
  have pairwise : ∀ x ∈ saveLocations, ∀ y ∈ saveLocations, y ≠ x → ∀ i j : Fin 8,
      BitVec.ofNat 64 x.2 + BitVec.ofNat 64 i.val ≠
      BitVec.ofNat 64 y.2 + BitVec.ofNat 64 j.val := by decide +kernel
  exact pairwise slot included

set_option maxHeartbeats 2500000 in
theorem saved_frame_cells (s : CPU) (a : Addr)
    (outside : ∀ i < 104, a ≠ frameSP s + BitVec.ofNat 64 i) :
    (openedState s).mem.cells a = s.mem.cells a := by
  have foldKept (locations : List (Reg × Nat)) (m : Memory)
      (fits : ∀ slot ∈ locations, slot.2 + 8 ≤ 104) :
      (locations.foldl (wordFold (frameSP s) s.reg) m).cells a = m.cells a := by
    induction locations generalizing m with
    | nil => rfl
    | cons slot rest ih =>
      rw [List.foldl_cons, ih _ (fun q member => fits q (List.mem_cons_of_mem _ member))]
      have separated : 8 ≤ (a - (frameSP s + BitVec.ofNat 64 slot.2)).toNat := by
        by_contra close
        let i := (a - (frameSP s + BitVec.ofNat 64 slot.2)).toNat
        have limit : i < 8 := Nat.lt_of_not_ge close
        have slotFit := fits slot List.mem_cons_self
        have address : a = frameSP s + BitVec.ofNat 64 (slot.2 + i) := by
          rw [BitVec.ofNat_add, ← BitVec.add_assoc]
          exact (address_reconstruct (frameSP s + BitVec.ofNat 64 slot.2) a).symm
        exact outside (slot.2 + i) (by omega) address
      exact store_outside .double m _ a (s.reg slot.1) separated
  have fits : ∀ slot ∈ saveLocations, slot.2 + 8 ≤ 104 := by decide +kernel
  rw [(entry_effect s).memory]
  change (saveLocations.foldl (wordFold (frameSP s) s.reg) s.mem).cells a = _
  exact foldKept _ _ fits

theorem saved_frame_keeps (s : CPU) (a : Addr)
    (outside : ∀ i < 104, a ≠ frameSP s + BitVec.ofNat 64 i) :
    (openedState s).mem.read8 a = s.mem.read8 a := by
  exact Crypto.ARM64.Imported.read8_of_cell _ (saved_frame_cells s a outside)

theorem entry_sequence (s : CPU)
    (apart : ∀ j < 8, ∀ i < 104, s.reg 10 + 104 + BitVec.ofNat 64 j ≠ frameSP s + BitVec.ofNat 64 i) :
    (openedState s).reg 11 = s.mem.read64 (s.reg 10 + 104) := by
  rw [(entry_effect s).sequence]
  apply Discv5.Reseed.RISCV64.read64_of_bytes
  intro j
  exact saved_frame_keeps s _ (apart _ j.isLt)

end Discv5.RecordBuild.RISCV64
