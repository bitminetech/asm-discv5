import ImportedProofs.Discv5PacketDecode.ARM64.Descriptors
import Reference.Discv5PacketDecodeAuth

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Discv5.Bucket.ARM64 (write64_outside)
open Discv5.Copy.ARM64 (Within readBytes readBytes_length read_written writeBytes_append)
open EthLibPacket.Networking.Discv5 (Authdata NodeId)
open EthLibPacket.Cryptography.Aes (Block)

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

private theorem writeCopyWord (m src : Memory) (a b : Addr) :
    m.write64 a (src.read64 b) = m.writeBytes a (readBytes src b 8) := by
  simp only [Memory.write64, Memory.read64, Memory.writeBytes, readBytes, BitVec.extractLsb'_append_eq_ite]
  simp [BitVec.add_assoc]

private theorem copy_iv_words (s : State) (packet : ByteList) :
    let m := frameMem s 96#64
    let a := s.readReg64 .x2
    let b := packetPayload s packet
    ((m.write64 a (s.mem.read64 b)).write64 (a + 8#64) (s.mem.read64 (b + 8#64))) =
      m.writeBytes a (readBytes s.mem b 8 ++ readBytes s.mem (b + 8#64) 8) := by
  simp only [writeCopyWord, writeBytes_append, readBytes_length]

private theorem maskMemory_iv_byte {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    {packet : ByteList} {nodeId : NodeId} (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (i : Fin 16) : (maskMemory s packet).read8 (s.readReg64 .x2 + BitVec.ofNat 64 i.val) =
      s.mem.read8 (packetPayload s packet + BitVec.ofNat 64 i.val) := by
  let a := s.readReg64 .x2
  let b := packetPayload s packet
  let p := a + BitVec.ofNat 64 i.val
  let m := frameMem s 96#64
  let bytes := readBytes s.mem b 8 ++ readBytes s.mem (b + 8#64) 8
  have hp : (headerBuffer s).Contains p :=
    caller_region_contains_offset _ entry.headerAccess.valid i.val
      (by have := i.isLt; change i.val < 1064; omega)
  have noStack : ¬(stackBuffer s).Contains p := fun h => entry.headerStack p ⟨hp, h⟩
  have wr (o : Nat) (fits : o + 8 ≤ 1040) :
      ¬Within (localBase s + BitVec.ofNat 64 o) 8 p := by
    rintro ⟨j, small, address⟩
    apply noStack
    rw [address, local_base_eq, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ entry.stackAccess.valid _
      (by change 1424 + (o + j) < 2560; omega)
  have first : ¬Within (localBase s) 8 p := by simpa using wr 0 (by decide)
  have st : (maskMemory s packet).cells p = (m.writeBytes a bytes).cells p := by
    simp only [maskMemory, listHeader, BitVec.add_assoc, show 520#64 + 8#64 = 528#64 by decide,
      show 520#64 + 16#64 = 536#64 by decide]
    rw [write64_outside _ _ _ _ (wr 528 (by decide)), write64_outside _ _ _ _ (wr 520 (by decide)),
      write64_outside _ _ _ _ (wr 536 (by decide)), write64_outside _ _ _ _ (wr 8 (by decide)),
      write64_outside _ _ _ _ first, write64_outside _ _ _ _ (wr 16 (by decide))]
    exact congrArg (fun mem : Memory => mem.cells p) (copy_iv_words s packet)
  have width : bytes.length = 16 := by simp [bytes, readBytes_length]
  have after := read_written m a bytes (by rw [width]; decide)
  have bval := List.getElem_of_eq after (by rw [readBytes_length, width]; exact i.isLt)
  rw [readBytes_nth _ _ _ _ (by rw [width]; exact i.isLt)] at bval
  change (maskMemory s packet).read8 p = _
  rw [read8_of_cell p st, bval]
  by_cases first : i.val < 8
  · have left : i.val < (readBytes s.mem b 8).length := by rwa [readBytes_length]
    exact (List.getElem_append_left left).trans (readBytes_nth _ _ _ _ first)
  · have left : (readBytes s.mem b 8).length ≤ i.val := by rw [readBytes_length]; omega
    have right : i.val - 8 < 8 := by have := i.isLt; omega
    rw [List.getElem_append_right left]
    simp only [readBytes_length]
    rw [readBytes_nth _ _ _ _ right, BitVec.add_assoc, ← BitVec.ofNat_add]
    change s.mem.read8 (b + BitVec.ofNat 64 (8 + (i.val - 8))) = _
    rw [show 8 + (i.val - 8) = i.val by omega]

theorem Entry.ctr_iv {base copy ctr loadBE : Addr} {calls : CallWords} {s v : State}
    {packet : ByteList} {nodeId : NodeId} (entry : Entry base copy ctr loadBE calls s packet nodeId)
    (size : wellSized packet)
    (frame : ∀ p, ¬(maskedTarget s packet).Contains p → v.mem.cells p = (maskMemory s packet).cells p) :
    ∃ iv : Block, Authdata.vectorOf 16 (packet.bytes.data.toList.take 16) = some iv ∧
      ∀ i : Fin 16, v.mem.read8 (s.readReg64 .x2 + BitVec.ofNat 64 i.val) = iv[i].toBitVec := by
  have enough : 16 ≤ packet.bytes.size := by have := size.1; omega
  have length : (packet.bytes.data.toList.take 16).length = 16 := by
    rw [List.length_take, Array.length_toList]
    exact Nat.min_eq_left enough
  obtain ⟨iv, dec, items⟩ := vectorOf_exists length
  refine ⟨iv, dec, ?_⟩
  intro i
  let p := s.readReg64 .x2 + BitVec.ofNat 64 i.val
  have hp : (headerBuffer s).Contains p :=
    caller_region_contains_offset _ entry.headerAccess.valid i.val
      (by have := i.isLt; change i.val < 1064; omega)
  have outside : ¬(maskedTarget s packet).Contains p := by
    intro maskedDst
    exact entry.headerStack p ⟨hp, regionSlice_inside _ _ _ entry.stackAccess.valid
      (masked_target_fit s packet) p maskedDst⟩
  rw [read8_of_cell p (frame p outside), maskMemory_iv_byte entry i]
  have idx : i.val < packet.bytes.size := Nat.lt_of_lt_of_le i.isLt enough
  have original := entry.packetEncoding.bytes ⟨i.val, idx⟩
  rw [getElem!_pos packet.bytes i.val idx] at original
  rw [packetPayload, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply original.trans
  congr 1
  have kth := List.getElem_of_eq items (i := i.val) (by simp)
  rw [List.getElem_take, Array.getElem_toList] at kth
  exact kth.symm

end Discv5.PacketDecode.ARM64
