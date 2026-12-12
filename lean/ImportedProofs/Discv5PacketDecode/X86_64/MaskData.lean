import ImportedProofs.Discv5PacketDecode.X86_64.CopySlices

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList regionSlice regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Copy.X86_64 (readBytes)

theorem mask_list_length (packet : ByteArray) :
    (maskInput packet).bytes.size = (masked packet).length := by
  change (masked packet).toArray.size = _
  rw [List.size_toArray]

theorem encoded_mask_slice (initial : Cpu) (packet : ByteList) (m : Mem)
    (loaded : EncodedByteList (byteView m) initial.regs.rdi packet) :
    Bytes m (maskSource initial packet).base (masked packet.bytes) := by
  intro i hi
  have available : i + 16 < packet.bytes.size := by
    have width := masked_length packet.bytes
    rw [width] at hi
    have := Nat.min_le_right 496 (packet.bytes.size - 16)
    omega
  have item := loaded.bytes ⟨i + 16, available⟩
  have address :
      (maskSource initial packet).base + BitVec.ofNat 64 i =
        initial.regs.rdi + BitVec.ofNat 64 (packet.offset + (i + 16)) := by
    change (initial.regs.rdi + BitVec.ofNat 64 (packet.offset + 16)) + BitVec.ofNat 64 i = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_right_comm, Nat.add_assoc]
  rw [address]
  have octet : (masked packet.bytes)[i] = packet.bytes[i + 16] := by
    simp only [masked, List.getElem_take, List.getElem_drop, Array.getElem_toList]
    congr 1
    omega
  rw [octet]
  simpa only [Crypto.X86_64.byteView_read, getElem!_pos packet.bytes (i + 16) available] using item

theorem Entry.retained_packet {p : Program} {a : Authority} {initial current next : Cpu}
    {packet : ByteList} {node : EthLibPacket.Networking.Discv5.NodeId}
    (entry : Entry p a initial packet node) (encoded : EncodedByteList (byteView current.mem) initial.regs.rdi packet)
    (agreement : ∀ x, (p.scope initial packet.size).shared x → next.mem.read x = current.mem.read x) :
    EncodedByteList (byteView next.mem) initial.regs.rdi packet := by
  have saved := encoded_agree (before := current.mem) (after := next.mem) entry.packetPlaced
    (fun x inside => agreement x (.inl inside)) 0 entry.packetLayout (by simp [packetRegion])
    (by simpa [packetRegion] using encoded)
  simpa [packetRegion] using saved

theorem Entry.mask_copy_data {p : Program} {a : Authority} {initial before : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    (sized : WellSized packet) (prepared : MaskPrepared initial before packet)
    (atCall : before.rip = Callee.copyMasked.pc p) (images : Images p before)
    (packed : EncodedByteList (byteView before.mem) initial.regs.rdi packet) :
    let child := CallState before p.copy
    ∃ out trace, Discv5.Copy.X86_64.Completed child out trace ∧
      trace.length = (masked packet.bytes).length + 4 ∧
      out.ms = none ∧ out.regs.get .rsp = privateStack initial ∧ out.rip = p.wrapper + 168#64 ∧
      out.regs.get .rbp = initial.regs.get .rsi ∧ out.regs.get .r12 = initial.regs.get .rdx ∧
      out.flags.df = false ∧ out.regs.r14 = BitVec.ofNat 64 packet.bytes.size ∧ Images p out ∧
      Bytes out.mem (maskTarget initial packet).base (masked packet.bytes) ∧
      ∀ x, ¬(maskTarget initial packet).Contains x → out.mem.read x = child.mem.read x := by
  let child := CallState before p.copy
  have loan := entry.mask_copy_loan sized prepared atCall images
  obtain ⟨out, trace, ran, budget, live, sp, pc, saved, _, copied, _, childFrame⟩ := entry.copy_returns loan
  have source : child.regs.rsi = (maskSource initial packet).base := by
    change before.regs.get .rsi = _
    rw [prepared.src, packetData, maskSource, regionSlice, BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have target : child.regs.rdi = (maskTarget initial packet).base := by
    change before.regs.get .rdi = _
    rw [prepared.dst, privateStack_base initial 24]
    rfl
  have length : child.regs.rdx.toNat = (masked packet.bytes).length := by
    have small : (maskInput packet.bytes).bytes.size < 2^64 := by
      rw [mask_input_count]
      exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by decide)
    change (before.regs.get .rdx).toNat = _
    rw [prepared.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, mask_list_length]
  have sourceFrame (x : Val) (held : (p.scope initial packet.size).shared x) :
      child.mem.read x = before.mem.read x :=
    call_write_frame prepared.sp entry.child_slot_valid
      (fun h => entry.apart x held (entry.child_slot_inside h))
  have original := encoded_mask_slice initial packet child.mem (entry.retained_packet packed sourceFrame)
  have wraps (x : Val) : (Discv5.Copy.X86_64.destination child).Contains x ↔
      (maskTarget initial packet).Contains x := by
    change ((⟨child.regs.rdi, child.regs.rdx.toNat⟩ : Region).Contains x) ↔ _
    rw [target, length, ← mask_list_length]
    rfl
  have untouched (x : Val) (outside : ¬(maskTarget initial packet).Contains x) : out.mem.read x = child.mem.read x :=
    childFrame x (fun h => outside ((wraps x).mp h))
  have loaded := entry.images_frame loan.images (fun x held => untouched x (fun hit =>
    entry.apart x held (.inr (regionSlice_inside _ _ _ entry.stack_valid (mask_target_fits packet) x hit))))
  rw [source, target, length] at copied
  refine ⟨out, trace, ran, budget.trans (congrArg (· + 4) length), live, ?_, ?_, ?_, ?_, ?_,
    ?_, loaded, original.copy copied, untouched⟩
  · exact sp.trans (by change before.regs.get .rsp - 8#64 + 8#64 = _; rw [BitVec.sub_add_cancel, prepared.sp])
  · rw [pc, call_return_slot, atCall, Callee.pc, BitVec.add_assoc]
    rfl
  · exact (congrArg (fun s : Cpu => s.regs.rbp) saved).trans prepared.key
  · exact (congrArg (fun s : Cpu => s.regs.r12) saved).trans prepared.header
  · exact (congrArg (fun s : Cpu => s.flags.df) saved).trans prepared.direction
  · exact (congrArg (fun s : Cpu => s.regs.r14) saved).trans prepared.length

end Discv5.PacketDecode.X86_64
