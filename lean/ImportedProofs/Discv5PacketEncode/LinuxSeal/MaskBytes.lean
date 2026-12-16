import ImportedProofs.Discv5PacketEncode.LinuxSeal.Permissions
import ImportedProofs.Discv5PacketEncode.RISCV64CipherImages
import ImportedProofs.Discv5PacketDecode.RISCV64.CtrLinux

namespace Discv5.PacketSeal.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (CallAccess Address)
open Crypto.AES128CTR.RISCV64
open Crypto.AES128CTR (readCounter readCounter_block)
open Crypto.ChaCha20 (atByte)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (address_reconstruct allPerm_true_iff)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.SendWhoareyou.RISCV64 (ctr_decoded_width)
open Discv5.PacketEncode
open Discv5.PacketEncode.RISCV64 (MaskSite mask_grants mask_regions mask_images maskImage mask_scope narrow_scoped)
open EthLibPacket.Networking.Discv5
open EthLibPacket.Cryptography.Aes (Block)

set_option maxRecDepth 28000
set_option maxHeartbeats 4100000

variable {base link : Addr} {l : Layout} {i j : Input} {a b : Authdata} {f : Discv5.PacketEncode.Frame}
    {s t : CPU}

theorem ctr_mask_input {q : CPU}
    (encoded : EncodedByteList q.mem (q.reg 12#5) (plainList i a)) :
    ∀ idx (fit : idx < (plainList i a).bytes.size),
      q.mem.read8 (atByte (wrapperSource q) idx) = (plainList i a).bytes[idx].toBitVec := by
  intro idx fit
  have byte := encoded.bytes ⟨idx,fit⟩
  change q.mem.read8 (q.reg 12#5 + BitVec.ofNat 64 (24 + idx)) = _ at byte
  rw [getElem!_pos (plainList i a).bytes idx fit] at byte
  change q.mem.read8 ((q.mem.read64 (q.reg 12#5 + 8#64) + q.reg 12#5) + BitVec.ofNat 64 idx) = _
  rw [encoded.offset]
  change q.mem.read8 (24#64 + q.reg 12#5 + BitVec.ofNat 64 idx) = _
  rw [BitVec.add_comm (24#64) _, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact byte

theorem ctr_counter_block {q : CPU} {iv : Block}
    (encoded : ∀ i : Fin 16, q.mem.read8 (atByte (q.reg 11#5) i.val) = iv[i].toBitVec) :
    (readCounter q.mem (q.reg 11#5)).block = iv := by
  rw [readCounter_block]
  apply Vector.ext
  intro idx fit
  simp only [Vector.getElem_ofFn]
  change UInt8.ofBitVec (q.mem.read8 (atByte (q.reg 11#5) idx)) = iv[idx]
  rw [encoded ⟨idx,fit⟩]
  rfl

theorem ctr_user_fetch {base : Addr} {mem : Memory}
    (exec : ∀ r : CtrRoutine, mem.canExec (r.address base) (byteLength r.bytes + 2) = true)
    (r : CtrRoutine) (pc : Addr) (op : Crypto.AES128CTR.RISCV64.Op)
    (decoded : r.decode (pc - r.address base).toNat = some op) :
    mem.canExec pc 4 = true := by
  let offset := (pc - r.address base).toNat
  have decodedLength := r.decode_extent decoded
  have opLength := ctr_decoded_width decoded
  have fit : offset + 4 ≤ (byteLength r.bytes + 2) := by
    change offset + op.width ≤ byteLength r.bytes at decodedLength
    omega
  have address : pc = (r.address base) + BitVec.ofNat 64 offset :=
    (address_reconstruct _ _).symm
  apply (allPerm_true_iff _ (·.x) _ _).mpr
  intro i inside
  rw [address, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact (allPerm_true_iff _ (·.x) _ _).mp (exec r) (offset + i) (by omega)

theorem ctr_mask_output (site : MaskSite l f link s) (data : MaskData s.mem l f i a)
    (sizes : Buffers l i a)
    (result : WrapperSuccessResult s t (maskingKey i.destination) (plainList i a).bytes) :
    EncodedByteList t.mem f.masked.base (maskList i a) := by
  have capacity : wrapperOutputCapacity s = 520#64 := by
    change s.mem.read64 (s.reg 13#5) = _
    rw [site.arg3]; exact data.capacity
  have count : wrapperInputCount s = BitVec.ofNat 64 (plainList i a).bytes.size := by
    change s.mem.read64 (s.reg 12#5 + 16#64) = _
    rw [site.arg2]; exact data.input.count
  have length : (maskList i a).bytes.size = (plainList i a).bytes.size := sizes.equalLen
  have counter : (readCounter s.mem (s.reg 11#5)).block = i.iv := by
    apply ctr_counter_block
    intro j
    rw [site.arg1]
    exact data.iv.vector j
  rw [← site.arg3]
  refine ⟨result.capacity.trans capacity,result.offset,?_,?_⟩
  · rw [length]
    exact result.count.trans count
  · intro k
    have inside : k.val < (plainList i a).bytes.size := by rw [← length]; exact k.isLt
    have byte := result.payload k.val inside
    dsimp only at byte
    rw [counter] at byte
    change t.mem.read8 (s.reg 13#5 + BitVec.ofNat 64 (24 + k.val)) = _
    rw [getElem!_pos (maskList i a).bytes k.val k.isLt, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact byte

end Discv5.PacketSeal.RISCV64
