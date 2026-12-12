import ImportedProofs.Discv5PacketDecode.X86_64.CtrArgs

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLibPacket.Networking.Discv5 (Authdata NodeId)
open EthLibPacket.Cryptography.Aes (Block)

theorem Entry.mask_stage {p : Program} {a : Authority} {initial : Cpu} {packet : ByteList}
    {node : NodeId} (entry : Entry p a initial packet node) (size : WellSized packet) :
    ∃ iv : Block, Authdata.vectorOf 16 (packet.bytes.data.toList.take 16) = some iv ∧
    ∃ first before copied out last child,
      Replay p.wrapper p.calls a initial first (CallState before p.copy) ∧
      CopyLoan p initial (CallState before p.copy) packet.size ∧
      Discv5.Copy.X86_64.Completed (CallState before p.copy) out copied ∧
      copied.length = (masked packet.bytes).length + 4 ∧
      Replay p.wrapper p.calls a out last child ∧ CtrReady p initial child packet.bytes node iv ∧
      Discv5.Copy.X86_64.continuation child = p.wrapper + 192#64 ∧
      child.regs.get .r12 = initial.regs.get .rdx ∧ child.regs.r14 = BitVec.ofNat 64 packet.bytes.size ∧ child.flags.df = false ∧
      ∀ x, (spillRegion initial).Contains x → child.mem.read x = (savedMemory initial).read x := by
  obtain ⟨sizeTrace, current, sizeRun, sizeImages, sizePC, start, saved, direction, _⟩ := entry.size_prefix
  have atIv : current.rip = p.wrapper + 53#64 := by
    simpa [Nat.not_lt.mpr size.1, Nat.not_lt.mpr size.2] using sizePC
  obtain ⟨maskTrace, before, maskRun, images, pc, prepared, memory, holdsSpills⟩ :=
    entry.mask_prefix start atIv sizeImages size direction
  have setup := sizeRun.append maskRun
  have shared (x : Val) (held : (p.scope initial packet.size).shared x) :
      before.mem.read x = initial.mem.read x :=
    setup.unwritten x (fun writable => entry.apart x held (entry.authorityScope.write x writable))
  have packed := entry.retained_packet entry.packetBytes shared
  obtain ⟨out, copied, run, count, live, sp, resumePC, keyPtr, ivPtr, directionAfterCopy, length, outImages, mask, frame⟩ :=
    entry.mask_copy_data size prepared pc images packed
  have words := entry.descriptor_word_frame prepared (mask_prefix_words start size memory) frame
  obtain ⟨iv, decodeIV, headerIV⟩ := entry.mask_prefix_iv start size memory
  have ctrIV := entry.iv_after_copy prepared headerIV frame
  have ctrKey (i : Fin 16) : out.mem.read (Crypto.ChaCha20.atByte initial.regs.rsi i.val) =
      (EthLibPacket.Networking.Discv5.maskingKey node)[i].toBitVec := by
    let x := Crypto.ChaCha20.atByte initial.regs.rsi i.val
    have fit : i.val < (nodeIdRegion initial).bytes :=
      Nat.lt_of_lt_of_le i.isLt (by change 16 ≤ 32; decide)
    have held : (p.scope initial packet.size).shared x :=
      .inr (.inl (caller_region_contains_offset _ entry.nodePlaced i.val fit))
    have noTarget : ¬(maskTarget initial packet).Contains x := fun hit =>
      entry.apart x held (.inr (Crypto.HMACSHA256.regionSlice_inside _ _ _
        entry.stack_valid (mask_target_fits packet) x hit))
    have noSlot : ¬(childSlot initial).Contains x := fun hit =>
      entry.apart x held (entry.child_slot_inside hit)
    exact (frame x noTarget).trans
      ((call_write_frame prepared.sp entry.child_slot_valid noSlot).trans
      ((shared x held).trans (entry.node_key i)))
  obtain ⟨last, child, lastRun, ready, returnPC, header, childLength, frameCtr⟩ :=
    entry.ctr_args outImages resumePC live sp keyPtr ivPtr ctrKey ctrIV
      (mask_input_encoding words mask) words.destination length
  have entered := entry.mask_copy_retires prepared pc images
  refine ⟨iv, decodeIV, _, before, copied, out, last, child, setup.append entered,
    entry.mask_copy_loan size prepared pc images, run, count, lastRun, ready, returnPC, header, childLength, ?_, ?_⟩
  · exact (congrArg (·.2.2.2.2.2) lastRun.platform).trans directionAfterCopy
  · intro x held
    have noSlot := entry.spill_disjoint_slot held
    have noMask : ¬(maskTarget initial packet).Contains x := by
      apply entry.spill_disjoint_prefix _ held
      have fit : (maskInput packet.bytes).bytes.size ≤ 496 := by
        rw [mask_input_count]
        exact Nat.min_le_left _ _
      omega
    exact (frameCtr x noSlot).trans ((frame x noMask).trans
      ((call_write_frame prepared.sp entry.child_slot_valid noSlot).trans
        ((holdsSpills x held).trans (congrArg (fun m : Mem => m.read x) saved))))

end Discv5.PacketDecode.X86_64
