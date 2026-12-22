import ImportedProofs.Discv5PacketDecode.RISCV64.CtrLoan

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64
open Crypto.Baseline (Region)
open Crypto.AES128CTR.RISCV64 hiding constantRegion
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlice_subset)
open Crypto.Reference (ByteList)
open EthLibPacket.Networking.Discv5 (NodeId)
open Discv5.MessageDecrypt.RISCV64 (childView child_readable child_writable)

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

structure CtrDescriptors (q : CPU) (bytes : Nat) : Prop where
  offset : q.mem.read64 (q.reg 12 + 8#64) = 24#64
  count : (wrapperInputCount q).toNat = bytes
  outputCapacity : wrapperOutputCapacity q = 520#64
  payloadFits : bytes ≤ 496

structure CtrReadable (linked : LinkedImage) (initial q : CPU) : Prop where
  stack : ∀ p, (stackBuffer initial).Contains p → q.mem.canRead p 1 = true
  stackWrite : ∀ p, (stackBuffer initial).Contains p → q.mem.canWrite p 1 = true
  key : ∀ p, (nodeIdBuffer initial).Contains p → q.mem.canRead p 1 = true
  header : ∀ p, (headerBuffer initial).Contains p → q.mem.canRead p 1 = true
  constants : ∀ p, (constantRegion linked).Contains p → q.mem.canRead p 1 = true

theorem ctr_payload_room {q : CPU} {bytes : Nat} (descriptor : CtrDescriptors q bytes) :
    24 + (wrapperInputCount q).toNat ≤ (wrapperOutputCapacity q).toNat := by
  rw [descriptor.count, descriptor.outputCapacity]
  change 24 + bytes ≤ 520
  have := descriptor.payloadFits
  omega

theorem ctr_ready_regions {linked : LinkedImage} {initial q : CPU} {packet : ByteList} {node : NodeId}
    {bytes : Nat} (entry : Entry linked initial packet node) (regs : CtrRegisters initial q)
    (readable : CtrReadable linked initial q) (descriptor : CtrDescriptors q bytes) :
    WrapperCallRegions (ctrAddress linked) (borrowedCtr linked q) 520 520 := by
  obtain ⟨allocationAddr,frameAddr,_,_,keyAddr,ivAddr⟩ := ctr_region_addresses regs
  obtain ⟨⟨allocFit,frameFit,inputFit,outputFit⟩,alloc,frame,input,output,frameInput,frameOutput,
    allocInput,allocOutput,inputOutput⟩ := ctr_stack_parts entry regs
  obtain ⟨enough,stackAligned,inputAligned,outputAligned,keyAligned⟩ := ctr_stack_alignment entry regs
  have key p (h : (expandInputRegion q).Contains p) : (nodeIdBuffer initial).Contains p :=
    regionSlice_inside _ 0 16 entry.nodeIdAccess.valid (by change 0 + 16 ≤ 32; decide) p (keyAddr ▸ h)
  have iv p (h : (ctrCounterRegion q).Contains p) : (headerBuffer initial).Contains p :=
    regionSlice_inside _ 0 16 entry.headerAccess.valid (by change 0 + 16 ≤ 1064; decide) p (ivAddr ▸ h)
  have keyFit : (expandInputRegion q).Valid := keyAddr.symm ▸
    regionSlice_valid _ 0 16 entry.nodeIdAccess.valid (by change _ ≤ 32; decide)
  have ivFit : (ctrCounterRegion q).Valid := ivAddr.symm ▸
    regionSlice_valid _ 0 16 entry.headerAccess.valid (by change _ ≤ 1064; decide)
  let model := borrowedCtr linked q
  have allocationGrants : Crypto.AES128GCMAD.RISCV64.Writable model.mem (wrapperAllocation q) :=
    child_writable ⟨⟨allocFit, fun p h => readable.stack p (alloc p h)⟩,
      fun p h => readable.stackWrite p (alloc p h)⟩ (fun _ h => Or.inl h)
  have outputGrants : Crypto.AES128GCMAD.RISCV64.Writable model.mem (wrapperOutputRegion q 520) :=
    child_writable ⟨⟨outputFit, fun p h => readable.stack p (output p h)⟩,
      fun p h => readable.stackWrite p (output p h)⟩ (fun _ h => Or.inr h)
  have frameSubset : ∀ p, (wrapperFrameRegion q).Contains p → (wrapperAllocation q).Contains p := by
    rw [frameAddr, allocationAddr]
    exact regionSlice_subset _ 672 816 0 1488 entry.stackAccess.valid (by decide) (by decide)
      (by change 0 + 1488 ≤ 2640; decide)
  have inputGrants : Crypto.AES128GCMAD.RISCV64.Readable model.mem (wrapperInputRegion q 520) :=
    child_readable ⟨inputFit, fun p h => readable.stack p (input p h)⟩ (fun _ h => .inl (.inr (.inr (.inl h))))
  have keyGrants : Crypto.AES128GCMAD.RISCV64.Readable model.mem (expandInputRegion q) :=
    child_readable ⟨keyFit, fun p h => readable.key p (key p h)⟩ (fun _ h => .inl (.inl h))
  have ivGrants : Crypto.AES128GCMAD.RISCV64.Readable model.mem (ctrCounterRegion q) :=
    child_readable ⟨ivFit, fun p h => readable.header p (iv p h)⟩ (fun _ h => .inl (.inr (.inl h)))
  have constants : Crypto.AES128GCMAD.RISCV64.Readable model.mem (constantRegion linked) :=
    child_readable ⟨entry.constAccess.valid, readable.constants⟩ (fun _ h => .inl (.inr (.inr (.inr (.inl h)))))
  have capacity : (wrapperOutputCapacity model).toNat = 520 := by
    change (wrapperOutputCapacity q).toNat = 520
    rw [descriptor.outputCapacity]; rfl
  have source : wrapperSource model = q.reg 12 + 24#64 := by
    change wrapperSource q = _
    change q.mem.read64 (q.reg 12 + 8#64) + q.reg 12 = _
    rw [descriptor.offset, BitVec.add_comm]
  have sourceAligned : (wrapperSource model).toNat % 8 = 0 := by
    rw [source, BitVec.toNat_add]
    change (((q.reg 12).toNat + 24) % 2^64) % 8 = 0
    omega
  have room : (model.mem.read64 (model.reg 12#5 + 8#64)).toNat + (wrapperInputCount model).toNat ≤ 520 := by
    change (q.mem.read64 (q.reg 12 + 8#64)).toNat + (wrapperInputCount q).toNat ≤ 520
    rw [descriptor.offset, descriptor.count]
    change 24 + bytes ≤ 520
    have := descriptor.payloadFits
    omega
  have disjoint := (ctr_loan_parent entry regs).2.2
  refine ⟨⟨inputFit,outputFit,by decide,by decide,inputAligned,outputAligned,stackAligned,(show 816 ≤ (q.reg 2).toNat by omega),
    frameInput,frameOutput,inputGrants.bytes,outputGrants.bytes,
    fun p h => allocationGrants.bytes p (frameSubset p h),
    fun p h => allocationGrants.writes p (frameSubset p h)⟩,
    ⟨enough,stackAligned,allocationGrants.bytes,allocationGrants.writes,keyFit,keyAligned,keyGrants.bytes,
      constants.valid,by cases linked <;> decide +kernel,constants.bytes⟩,
    ⟨ivFit,ivGrants.bytes,sourceAligned,room⟩,le_of_eq capacity,outputGrants.writes,
    allocInput,allocOutput,?_,?_,?_,?_,inputOutput,?_⟩
  · exact fun p h => disjoint p (.inl h.1) (.inl h.2)
  · exact fun p h => disjoint p (.inl h.1) (.inr (.inl h.2))
  · exact fun p h => disjoint p (.inl h.1) (.inr (.inr (.inr (.inl h.2))))
  · exact fun p h => disjoint p (.inr h.1) (.inr (.inr (.inr (.inl h.2))))
  · exact fun p h => disjoint p (.inr h.2) (.inr (.inl h.1))

end Discv5.PacketDecode.RISCV64
