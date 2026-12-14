import ImportedProofs.Discv5PacketDecode.RISCV64.CtrArgs
import Proofs.AES128CTR.RISCV64WrapperGeometry

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64
open Crypto.Baseline (Region BorrowScope)
open Crypto.AES128CTR.RISCV64 hiding constantRegion
open Crypto.HMACSHA256 (stackRegion stackRegion_slice regionSlice regionSlice_inside
  regionSlice_valid regionSlices_disjoint disjoint_subsets)
open Crypto.Reference (ByteList)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

structure CtrRegisters (initial child : CPU) : Prop where
  stack : child.reg 2 = frameBase initial
  key : child.reg 10 = initial.reg 11
  counter : child.reg 11 = initial.reg 12
  input : child.reg 12 = frameBase initial + 112#64
  output : child.reg 13 = frameBase initial + 632#64

theorem ctr_region_addresses {initial child : CPU} (regs : CtrRegisters initial child) :
    wrapperAllocation child = regionSlice (stackBuffer initial) 0 1488 ∧
    wrapperFrameRegion child = regionSlice (stackBuffer initial) 672 816 ∧
    wrapperInputRegion child 520 = maskInput initial ∧
    wrapperOutputRegion child 520 = maskOutput initial ∧
    expandInputRegion child = regionSlice (nodeIdBuffer initial) 0 16 ∧
    ctrCounterRegion child = regionSlice (headerBuffer initial) 0 16 := by
  have allocation : child.reg 2 - 1488#64 = initial.reg 2 - 2640#64 := by
    rw [regs.stack, frameBase, BitVec.sub_sub]
    rfl
  have frame : child.reg 2 - 816#64 = initial.reg 2 - 1968#64 := by
    rw [regs.stack, frameBase, BitVec.sub_sub]
    rfl
  have input : child.reg 12 = initial.reg 2 - 1040#64 := by
    rw [regs.input, frameBase, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have output : child.reg 13 = initial.reg 2 - 520#64 := by
    rw [regs.output, frameBase, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  unfold stackBuffer
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stackRegion_slice _ _ _ _ (by decide)]
    unfold wrapperAllocation stackRegion
    exact congrArg (fun a => (⟨a,1488⟩ : Region)) allocation
  · rw [stackRegion_slice _ _ _ _ (by decide)]
    unfold wrapperFrameRegion stackRegion
    exact congrArg (fun a => (⟨a,816⟩ : Region)) frame
  · unfold maskInput stackBuffer
    rw [stackRegion_slice _ _ _ _ (by decide)]
    exact congrArg (fun a => (⟨a,520⟩ : Region)) input
  · unfold maskOutput stackBuffer
    rw [stackRegion_slice _ _ _ _ (by decide)]
    exact congrArg (fun a => (⟨a,520⟩ : Region)) output
  · simpa [expandInputRegion, nodeIdBuffer, regionSlice] using regs.key
  · simpa [ctrCounterRegion, headerBuffer, regionSlice] using regs.counter

theorem ctr_stack_parts {linked : LinkedImage} {initial child : CPU} {packet : ByteList} {node : NodeId}
    (entry : Entry linked initial packet node) (regs : CtrRegisters initial child) :
    ((wrapperAllocation child).Valid ∧ (wrapperFrameRegion child).Valid ∧
      (wrapperInputRegion child 520).Valid ∧ (wrapperOutputRegion child 520).Valid) ∧
    (∀ p, (wrapperAllocation child).Contains p → (stackBuffer initial).Contains p) ∧
    (∀ p, (wrapperFrameRegion child).Contains p → (stackBuffer initial).Contains p) ∧
    (∀ p, (wrapperInputRegion child 520).Contains p → (stackBuffer initial).Contains p) ∧
    (∀ p, (wrapperOutputRegion child 520).Contains p → (stackBuffer initial).Contains p) ∧
    (wrapperFrameRegion child).Disjoint (wrapperInputRegion child 520) ∧
    (wrapperFrameRegion child).Disjoint (wrapperOutputRegion child 520) ∧
    (wrapperAllocation child).Disjoint (wrapperInputRegion child 520) ∧
    (wrapperAllocation child).Disjoint (wrapperOutputRegion child 520) ∧
    (wrapperInputRegion child 520).Disjoint (wrapperOutputRegion child 520) := by
  obtain ⟨a,f,i,o,_,_⟩ := ctr_region_addresses regs
  rw [a,f,i,o]
  unfold maskInput maskOutput
  have valid := entry.stackAccess.valid
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact regionSlice_valid _ 0 1488 valid (by change _ ≤ 2640; decide)
  · exact regionSlice_valid _ 672 816 valid (by change _ ≤ 2640; decide)
  · exact regionSlice_valid _ 1600 520 valid (by change _ ≤ 2640; decide)
  · exact regionSlice_valid _ 2120 520 valid (by change _ ≤ 2640; decide)
  · exact regionSlice_inside _ 0 1488 valid (by change _ ≤ 2640; decide)
  · exact regionSlice_inside _ 672 816 valid (by change _ ≤ 2640; decide)
  · exact regionSlice_inside _ 1600 520 valid (by change _ ≤ 2640; decide)
  · exact regionSlice_inside _ 2120 520 valid (by change _ ≤ 2640; decide)
  · exact regionSlices_disjoint _ 672 816 1600 520 valid (by decide) (by change _ ≤ 2640; decide)
  · exact regionSlices_disjoint _ 672 816 2120 520 valid (by decide) (by change _ ≤ 2640; decide)
  · exact regionSlices_disjoint _ 0 1488 1600 520 valid (by decide) (by change _ ≤ 2640; decide)
  · exact regionSlices_disjoint _ 0 1488 2120 520 valid (by decide) (by change _ ≤ 2640; decide)
  · exact regionSlices_disjoint _ 1600 520 2120 520 valid (by decide) (by change _ ≤ 2640; decide)

theorem ctr_stack_alignment {linked : LinkedImage} {initial child : CPU} {packet : ByteList} {node : NodeId}
    (entry : Entry linked initial packet node) (regs : CtrRegisters initial child) :
    1488 ≤ (child.reg 2).toNat ∧ (child.reg 2).toNat % 16 = 0 ∧
    (child.reg 12).toNat % 8 = 0 ∧ (child.reg 13).toNat % 8 = 0 ∧ (child.reg 10).toNat % 8 = 0 := by
  have enough := entry.stackAvailable
  have aligned := frame_aligned entry
  refine ⟨?_, regs.stack ▸ aligned, ?_, ?_, regs.key ▸ entry.argumentsAligned 11 (by decide)⟩
  · rw [regs.stack, frameBase, BitVec.toNat_sub_of_le]
    · change 1488 ≤ (initial.reg 2).toNat - 1152
      omega
    · change 1152 ≤ (initial.reg 2).toNat
      omega
  · rw [regs.input, BitVec.toNat_add]
    change (((frameBase initial).toNat + 112) % 2^64) % 8 = 0
    omega
  · rw [regs.output, BitVec.toNat_add]
    change (((frameBase initial).toNat + 632) % 2^64) % 8 = 0
    omega

end Discv5.PacketDecode.RISCV64
