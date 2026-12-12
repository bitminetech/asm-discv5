import ImportedProofs.Discv5PacketDecode.X86_64.AuthLengthPath

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open EthLibPacket.Networking.Discv5 (NodeId)
open EthLibPacket.Cryptography.Aes (Block)

theorem trunc_widen {width : Nat} (size : Size) (small : width ≤ size.bits) (v : BitVec width) :
    Value.trunc size (v.setWidth 64) = v.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  by_cases inside : i < size.bits
  · exact Value.trunc_getLsbD_low _ _ _ inside
  · rw [Value.trunc_getLsbD_high _ _ _ (Nat.le_of_not_lt inside)]
    simp only [BitVec.getLsbD_setWidth, bound, decide_true, Bool.true_and]
    exact (BitVec.getLsbD_of_ge _ _ (by omega)).symm

theorem read_byte_extended (m : Mem) (x : Val) :
    Value.zext .b (m.readSize .b x) = (m.read x).setWidth 64 := by
  have read : m.readSize .b x = (m.read x).setWidth 64 := by
    unfold Mem.readSize
    change ((0#64 <<< 8) ||| (m.read x).setWidth 64) = _
    simp
  rw [read]
  exact trunc_widen .b (by decide) _

theorem ClearPrefix.auth_length_value {p : Program} {initial s : Cpu} {packet : ByteList}
    {node : NodeId} {iv : Block} (ready : ClearPrefix p initial s packet node iv) (size : WellSized packet) :
    (authLengthValue s).toNat = authSize (clearBytes packet node iv) := by
  let bytes := clearBytes packet node iv
  have enough : 23 ≤ bytes.length := by
    change 23 ≤ (clearBytes packet node iv).length
    rw [clear_bytes_length]
    have floor := size.1
    omega
  have hi : 21 < bytes.length := by omega
  have lo : 22 < bytes.length := by omega
  have first := ready.plaintext 21 hi
  have last := ready.plaintext 22 lo
  change s.mem.read (plaintextBase initial + 21#64) = bytes[21].toBitVec at first
  change s.mem.read (plaintextBase initial + 22#64) = bytes[22].toBitVec at last
  have pair : (bytes.drop 21).take 2 = [bytes[21], bytes[22]] := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_cons, List.length_nil]
      omega
    · intro i _ right
      have cases : i = 0 ∨ i = 1 := by simp only [List.length_cons, List.length_nil] at right; omega
      rcases cases with rfl | rfl <;> simp [List.getElem_take, List.getElem_drop]
  change (authLengthValue s).toNat = authSize bytes
  unfold authLengthValue authSize
  rw [ready.source, read_byte_extended, read_byte_extended, first, last, pair]
  let a := bytes[21].toBitVec
  let b := bytes[22].toBitVec
  change (Value.trunc .d (a.setWidth 64 <<< 8#64 ||| b.setWidth 64)).toNat =
    EthLibPacket.Base.ByteOrder.ofBE [bytes[21], bytes[22]]
  have concat : a.setWidth 64 <<< 8#64 ||| b.setWidth 64 = (a ++ b).setWidth 64 :=
    (BitVec.setWidth_append_eq_shiftLeft_setWidth_or (b := a) (b' := b) (w'' := 64)).symm
  rw [concat, trunc_widen .d (by decide), BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_append,
    EthLibPacket.Base.ByteOrder.ofBE_eq_foldl]
  simp only [a, b, UInt8.toNat_toBitVec, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
  have small : bytes[22].toNat < 2^8 := (bytes[22].toBitVec).isLt
  rw [← Nat.shiftLeft_add_eq_or_of_lt small, Nat.shiftLeft_eq, Nat.mul_comm]

theorem remaining_packet_size (packet : ByteList) (size : WellSized packet) :
    (BitVec.ofNat 64 packet.bytes.size - 39#64).toNat = packet.bytes.size - 39 := by
  have short : packet.bytes.size < 2^64 := Nat.lt_of_le_of_lt size.2 (by decide)
  have count : (BitVec.ofNat 64 packet.bytes.size).toNat = packet.bytes.size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt short]
  have enough : (39#64).toNat ≤ (BitVec.ofNat 64 packet.bytes.size).toNat := by
    rw [count]
    have floor := size.1
    change 39 ≤ packet.bytes.size
    omega
  rw [BitVec.toNat_sub_of_le enough, count]
  rfl

end Discv5.PacketDecode.X86_64
