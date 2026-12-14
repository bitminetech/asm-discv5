import ImportedProofs.Discv5PacketDecode.RISCV64.CtrCall

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64
open Crypto.Reference (ByteList AES128Key)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.AES128CTR.RISCV64
open Crypto.AES128CTR (readCounter readCounter_block)
open Crypto.ChaCha20 (atByte)
open EthLibPacket.Networking.Discv5 (NodeId maskingKey)
open EthLibPacket.Cryptography.Aes (Block)
open Discv5.MessageDecrypt.RISCV64 (restoreRights)

set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

def maskInputValue (packet : ByteArray) : ByteList := ⟨520, 24, ⟨(masked packet).toArray⟩⟩
def maskOutputValue (packet : ByteArray) (node : NodeId) (iv : Block) : ByteList :=
  ⟨520, 24, unmasked node iv (maskInputValue packet).bytes⟩

theorem mask_input_length (packet : ByteArray) : (maskInputValue packet).bytes.size = min 496 (packet.size - 16) := by
  change (masked packet).toArray.size = _
  rw [List.size_toArray, masked_length]

theorem ctr_mask_descriptors {q : CPU} {packet : ByteArray}
    (encoded : EncodedByteList q.mem (q.reg 12) (maskInputValue packet))
    (capacity : wrapperOutputCapacity q = 520#64) :
    CtrDescriptors q (maskInputValue packet).bytes.size := by
  have tiny : (maskInputValue packet).bytes.size ≤ 496 := by
    rw [mask_input_length]
    exact Nat.min_le_left _ _
  refine ⟨encoded.offset, ?_, capacity, tiny⟩
  change (q.mem.read64 (q.reg 12 + 16#64)).toNat = _
  rw [encoded.count, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

theorem ctr_mask_input {q : CPU} {packet : ByteArray}
    (encoded : EncodedByteList q.mem (q.reg 12) (maskInputValue packet)) :
    ∀ i (fit : i < (maskInputValue packet).bytes.size),
      q.mem.read8 (atByte (wrapperSource q) i) = (maskInputValue packet).bytes[i].toBitVec := by
  intro i fit
  have byte := encoded.bytes ⟨i,fit⟩
  change q.mem.read8 (q.reg 12 + BitVec.ofNat 64 (24 + i)) = _ at byte
  rw [getElem!_pos (maskInputValue packet).bytes i fit] at byte
  change q.mem.read8 ((q.mem.read64 (q.reg 12 + 8#64) + q.reg 12) + BitVec.ofNat 64 i) = _
  rw [encoded.offset]
  change q.mem.read8 (24#64 + q.reg 12 + BitVec.ofNat 64 i) = _
  rw [BitVec.add_comm (24#64) _, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact byte

theorem ctr_counter_block {q : CPU} {iv : Block}
    (encoded : ∀ i : Fin 16, q.mem.read8 (atByte (q.reg 11#5) i.val) = iv[i].toBitVec) :
    (readCounter q.mem (q.reg 11#5)).block = iv := by
  rw [readCounter_block]
  apply Vector.ext
  intro i fit
  simp only [Vector.getElem_ofFn]
  change UInt8.ofBitVec (q.mem.read8 (atByte (q.reg 11#5) i)) = iv[i]
  rw [encoded ⟨i,fit⟩]
  rfl

theorem ctr_mask_output {linked : LinkedImage} {q nativeOut : CPU} {node : NodeId}
    {packet : ByteArray} {iv : Block}
    (desc : CtrDescriptors q (maskInputValue packet).bytes.size)
    (encodedIV : ∀ i : Fin 16, q.mem.read8 (atByte (q.reg 11#5) i.val) = iv[i].toBitVec)
    (result : WrapperSuccessResult (borrowedCtr linked q) nativeOut (maskingKey node)
      (maskInputValue packet).bytes) :
    EncodedByteList (restoreRights q nativeOut).mem (q.reg 13) (maskOutputValue packet node iv) := by
  let model := borrowedCtr linked q
  have capacity : wrapperOutputCapacity model = 520#64 := desc.outputCapacity
  have count : wrapperInputCount model = BitVec.ofNat 64 (maskInputValue packet).bytes.size :=
    (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := desc.payloadFits; omega)]
      exact desc.count))
  have length : (maskOutputValue packet node iv).bytes.size = (maskInputValue packet).bytes.size :=
    unmasked_length _ _ _
  have counter : (readCounter model.mem (model.reg 11#5)).block = iv :=
    ctr_counter_block (q := model) encodedIV
  refine ⟨result.capacity.trans capacity, result.offset, ?_, ?_⟩
  · have actual := result.count.trans count
    change nativeOut.mem.read64 (q.reg 13 + 16#64) = _
    rw [length]
    exact actual
  · intro i
    have inside : i.val < (maskInputValue packet).bytes.size := by rw [← length]; exact i.isLt
    have byte := result.payload i.val inside
    dsimp only at byte
    rw [counter] at byte
    change nativeOut.mem.read8 (q.reg 13 + BitVec.ofNat 64 (24 + i.val)) = _
    rw [getElem!_pos (maskOutputValue packet node iv).bytes i.val i.isLt, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact byte

end Discv5.PacketDecode.RISCV64
