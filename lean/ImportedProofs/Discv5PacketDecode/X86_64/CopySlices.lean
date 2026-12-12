import ImportedProofs.Discv5PacketDecode.X86_64.MaskPrefix

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Copy.X86_64 (readBytes readBytes_length)

theorem readBytes_index (m : Mem) (address : Val) (n i : Nat) (fit : i < n) :
    (readBytes m address n)[i]'(by rw [readBytes_length]; exact fit) =
      m.read (address + BitVec.ofNat 64 i) := by
  induction n generalizing address i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [readBytes]
    | succ i =>
      have hi : i < n := by omega
      change (m.read address :: readBytes m (address + 1) n)[i + 1]'(by rw [List.length_cons, readBytes_length]; exact fit) = _
      rw [List.getElem_cons_succ, ih (address + 1) i hi]
      simp only [BitVec.ofNat_add]
      have addressEq : address + 1 + BitVec.ofNat 64 i = address + (BitVec.ofNat 64 i + 1#64) := by
        ac_rfl
      rw [addressEq]

theorem Bytes.copy {before after : Mem} {src dst : Val} {bytes : List UInt8}
    (loaded : Bytes before src bytes)
    (copied : readBytes after dst bytes.length = readBytes before src bytes.length) :
    Bytes after dst bytes := by
  intro i fit
  have same := List.getElem_of_eq copied (i := i) (by rwa [readBytes_length])
  rw [readBytes_index _ _ _ _ fit, readBytes_index _ _ _ _ fit] at same
  exact same.trans (loaded i fit)

def maskSource (initial : Cpu) (packet : ByteList) : Region :=
  regionSlice (packetRegion initial packet.size) (packet.offset + 16) (maskInput packet.bytes).bytes.size

def maskTarget (initial : Cpu) (packet : ByteList) : Region :=
  regionSlice (stackRegion initial) 1456 (maskInput packet.bytes).bytes.size

theorem mask_source_fits {packet : ByteList} (shape : packet.WellFormed) (size : WellSized packet) :
    packet.offset + 16 + (maskInput packet.bytes).bytes.size ≤ packet.size := by
  rw [mask_input_count]
  have enough := size.1
  have space := shape.2.2.2
  have take := Nat.min_le_right 496 (packet.bytes.size - 16)
  omega

theorem mask_target_fits (packet : ByteList) : 1456 + (maskInput packet.bytes).bytes.size ≤ 2544 := by
  have bound : (maskInput packet.bytes).bytes.size ≤ 496 := by
    rw [mask_input_count]; exact Nat.min_le_left _ _
  omega

theorem Entry.mask_copy_loan {p : Program} {a : Authority} {initial before : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    (size : WellSized packet) (prepared : MaskPrepared initial before packet)
    (pc : before.rip = Callee.copyMasked.pc p) (images : Images p before) :
    CopyLoan p initial (CallState before p.copy) packet.size := by
  let source := maskSource initial packet
  let target := maskTarget initial packet
  have small : (maskInput packet.bytes).bytes.size < 2^64 := by
    rw [mask_input_count]
    exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by decide)
  have count : before.regs.rdx.toNat = (maskInput packet.bytes).bytes.size := by
    change (before.regs.get .rdx).toNat = _
    rw [prepared.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have sf := mask_source_fits entry.packetLayout size
  have tf := mask_target_fits packet
  have srcShared (x : Val) (h : source.Contains x) : (p.scope initial packet.size).shared x :=
    .inl (regionSlice_inside _ _ _ entry.packetPlaced sf x h)
  have dstExclusive (x : Val) (h : target.Contains x) : (p.scope initial packet.size).exclusive x :=
    .inr (regionSlice_inside _ _ _ entry.stack_valid tf x h)
  apply entry.copy_loan_at .copyMasked rfl pc prepared.sp prepared.live prepared.direction images source target
  · have equal : source.base = before.regs.rsi := by
      change (packetRegion initial packet.size).base + BitVec.ofNat 64 (packet.offset + 16) = before.regs.get .rsi
      rw [prepared.src, packetData, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    exact congrArg₂ Region.mk equal count.symm
  · have equal : target.base = before.regs.rdi := by
      change (stackRegion initial).base + BitVec.ofNat 64 1456 = before.regs.get .rdi
      rw [prepared.dst, privateStack_base initial 24]
    exact congrArg₂ Region.mk equal count.symm
  · exact regionSlice_valid _ _ _ entry.packetPlaced sf
  · exact regionSlice_valid _ _ _ entry.stack_valid tf
  · exact fun x h => .inl (srcShared x h)
  · exact dstExclusive
  · intro x h
    exact entry.apart x (srcShared x h.1) (dstExclusive x h.2)
  · exact regionSlices_disjoint _ 1424 8 1456 (maskInput packet.bytes).bytes.size entry.stack_valid
      (by decide) tf

theorem Entry.mask_copy_retires {p : Program} {a : Authority} {initial before : Cpu} {packet : ByteList}
    {node : EthLibPacket.Networking.Discv5.NodeId} (entry : Entry p a initial packet node)
    (prepared : MaskPrepared initial before packet)
    (pc : before.rip = Callee.copyMasked.pc p) (images : Images p before) :
    Replay p.wrapper p.calls a before
      [(before.rip, Callee.copyMasked.op p, [⟨true, before.regs.get .rsp - 8#64, 8⟩])]
      (CallState before p.copy) :=
  Callee.retired .copyMasked before prepared.live pc images.wrapper entry.relocations
    (entry.call_target .copyMasked) (entry.call_grants .copyMasked pc prepared.sp)

end Discv5.PacketDecode.X86_64
