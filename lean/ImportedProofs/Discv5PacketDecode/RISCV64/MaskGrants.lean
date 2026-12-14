import ImportedProofs.Discv5PacketDecode.RISCV64.MaskArgs

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64

set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

theorem descriptor_permitted {linked : LinkedImage} {initial s : CPU} {packet : Crypto.Reference.ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry linked initial packet node)
    (frame : s.reg 2 = frameBase initial)
    (permissions : Discv5.Reseed.RISCV64.SamePermission initial s) :
    ∀ a ∈ descriptorTrace s, a.permitted s.mem = true := by
  intro action seen
  obtain ⟨index, loc, rfl⟩ := List.mem_map.mp seen
  have actual : index = 128#64 ∨ index = 112#64 ∨ index = 120#64 ∨
      index = 648#64 ∨ index = 632#64 ∨ index = 640#64 := by simpa using loc
  have positions : index.toNat % 8 = 0 ∧ index.toNat ≤ 648 := by
    rcases actual with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  obtain ⟨aligned, last⟩ := positions
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq, frame]
  refine ⟨?_, ?_⟩
  · have stack := frame_aligned entry
    rw [BitVec.toNat_add]
    omega
  · let delta := 1488 + index.toNat
    have valid := entry.stackAccess.valid
    have write := Crypto.ARM64.Imported.caller_region_write initial.mem (stackBuffer initial) valid
      entry.stackAccess.writes delta 8 (by change 1488 + index.toNat + 8 ≤ 2640; omega)
    have start : (stackBuffer initial).base + BitVec.ofNat 64 delta = frameBase initial + index := by
      change (initial.reg 2 - 2640#64) + BitVec.ofNat 64 (1488 + index.toNat) =
        (initial.reg 2 - 1152#64) + index
      simp only [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.sub_eq_add_neg, ← BitVec.add_assoc]
      have same : initial.reg 2 + -2640#64 + 1488#64 = initial.reg 2 + -1152#64 := by
        rw [BitVec.add_assoc]
        rfl
      rw [same]
      simp
    rw [start] at write
    change s.mem.allPerm (fun p => p.w && !p.x) (frameBase initial + index) 8 = true
    apply (Crypto.ARM64.Imported.allPerm_true_iff s.mem (fun p => p.w && !p.x) (frameBase initial + index) 8).mpr
    intro j width
    rw [← permissions (frameBase initial + index + BitVec.ofNat 64 j)]
    exact (Crypto.ARM64.Imported.allPerm_true_iff initial.mem (fun p => p.w && !p.x) _ _).mp
      write j width

end Discv5.PacketDecode.RISCV64
