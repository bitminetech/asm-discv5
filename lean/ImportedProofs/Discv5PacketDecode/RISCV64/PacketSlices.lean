import ImportedProofs.Discv5PacketDecode.RISCV64.IVArgs
import ImportedProofs.Discv5PacketDecode.RISCV64.CopyCall

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)
open EthLibPacket.Cryptography.Aes (Block)

set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

theorem encoded_mask_slice (m : Memory) (base : Addr) (packet : ByteList)
    (loaded : EncodedByteList m base packet) :
    Bytes m (base + BitVec.ofNat 64 (packet.offset + 16)) (masked packet.bytes) := by
  intro i hi
  have available : i + 16 < packet.bytes.size := by
    rw [masked_length] at hi
    have := Nat.min_le_right 496 (packet.bytes.size - 16)
    omega
  have item := loaded.bytes ⟨i + 16, available⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_right_comm, Nat.add_assoc]
  have octet : (masked packet.bytes)[i] = packet.bytes[i + 16] := by
    simp only [masked, List.getElem_take, List.getElem_drop, Array.getElem_toList]
    congr 1
    omega
  rw [octet]
  simpa only [getElem!_pos packet.bytes (i + 16) available] using item

def packetIV (packet : ByteArray) (fit : 16 ≤ packet.size) : Block :=
  Vector.ofFn fun i => packet[i.val]'(Nat.lt_of_lt_of_le i.isLt fit)

theorem packet_iv_bytes (m : Memory) (base : Addr) (packet : ByteList)
    (loaded : EncodedByteList m base packet) (fit : 16 ≤ packet.bytes.size) :
    Bytes m (base + BitVec.ofNat 64 packet.offset) (packetIV packet.bytes fit).toList := by
  intro i hi
  have within : i < 16 := by simpa using hi
  have held := loaded.bytes ⟨i, Nat.lt_of_lt_of_le within fit⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  simpa only [packetIV, Vector.getElem_toList, Vector.getElem_ofFn,
    getElem!_pos packet.bytes i (Nat.lt_of_lt_of_le within fit)] using held

theorem iv_args_source {s : CPU} {packet : ByteList}
    (encoded : EncodedByteList s.mem (s.reg 9) packet) :
    (ivArgs s).reg 11 = s.reg 9 + BitVec.ofNat 64 packet.offset ∧
    (ivArgs s).reg 20 = s.reg 9 + BitVec.ofNat 64 packet.offset := by
  exact ⟨(iv_shape s).2.1.trans (congrArg (s.reg 9 + ·) encoded.offset),
    (iv_shape s).2.2.2.1.trans (congrArg (s.reg 9 + ·) encoded.offset)⟩

theorem iv_copy_result {linked : LinkedImage} {layout : Discv5.Reseed.RISCV64.TranslatedMemory}
    {ordinary : Addr → Prop} {s out : CPU} {ready final : Crypto.RISCV64.SailPort.RegisterMachine}
    {packet : ByteList} (fit : 16 ≤ packet.bytes.size)
    (encoded : EncodedByteList s.mem (s.reg 9) packet)
    (copied : Discv5.MessageDecrypt.RISCV64.CopyResult (copyProfile linked) layout ordinary
      (enteredState linked 68 (ivArgs s)) out ready final) :
    Bytes out.mem (s.reg 19) (packetIV packet.bytes fit).toList := by
  have args := iv_shape s
  have src := (iv_args_source encoded).1
  intro i h
  have length : i < 16 := by simpa using h
  have actual := copied.copied i (by
    rw [entered_reg _ _ _ 12 (by decide), args.2.2.1]
    exact length)
  rw [entered_reg _ _ _ 10 (by decide), entered_reg _ _ _ 11 (by decide), args.1, src] at actual
  change out.mem.read8 (s.reg 19 + BitVec.ofNat 64 i) =
    (ivArgs s).mem.read8 (s.reg 9 + BitVec.ofNat 64 packet.offset + BitVec.ofNat 64 i) at actual
  rw [args.2.2.2.2.2.2] at actual
  exact actual.trans (packet_iv_bytes s.mem (s.reg 9) packet encoded fit i h)

end Discv5.PacketDecode.RISCV64
