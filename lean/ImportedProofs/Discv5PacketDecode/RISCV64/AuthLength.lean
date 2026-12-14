import ImportedProofs.Discv5PacketDecode.RISCV64.NonceResult

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (sameExec TranslatedMemory VirtualState PeerPlatform PeerWrite PeerLocalPath
  ScheduledCopyPath ObservationGranted NativeEffects applyPeer fetchGranules)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Copy.RISCV64 (Placement publicTrace)
open Discv5.Random.RISCV64 (CopyRegionGrant)
open Discv5.MessageDecrypt.RISCV64 (CopyResult)
open Crypto.ARM64.Imported (caller_region_read)
open EthLibPacket.Networking.Discv5 (NodeId)

set_option maxRecDepth 18000
set_option maxHeartbeats 450000

open Discv5.Reseed.RISCV64 (SamePermission)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

variable {linked : LinkedImage} {initial s : CPU} {packet : ByteList} {node : NodeId}
  {layout : TranslatedMemory} {ordinary : Addr → Prop} {start m : RegisterMachine}
  {placement : Placement}

open Crypto.AES128CTR.RISCV64 hiding constantRegion literalAddress Op
open Crypto.ChaCha20 (atByte)
open EthLibPacket.Networking.Discv5 (maskingKey)
open EthLibPacket.Cryptography.Aes (Block)
open Discv5.MessageDecrypt.RISCV64 (restoreRights noLogicalOutsideWrite)
open Crypto.Baseline (CallAccess)
open LeanRV64D
variable {iv : Block} {t : CPU}

open EthLibPacket.Networking.Discv5 (Authdata PROTOCOL_ID mask)
variable {plain : List UInt8} {flag : UInt8} {nonce : Vector UInt8 12}

theorem auth_length {bytes : List UInt8} (size : 47 ≤ bytes.length)
    (contents : Bytes s.mem (clearBase initial) bytes) :
    (staticBE16 s (clearBase initial + 21#64)).toNat = authSize bytes := by
  have hi : 21 < bytes.length := by omega
  have lo : 22 < bytes.length := by omega
  have first := contents 21 hi
  have last := contents 22 lo
  change s.mem.read8 (clearBase initial + 21#64) = bytes[21].toBitVec at first
  change s.mem.read8 (clearBase initial + 22#64) = bytes[22].toBitVec at last
  have pair : (bytes.drop 21).take 2 = [bytes[21], bytes[22]] := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_cons, List.length_nil]
      omega
    · intro i _ right
      have cases : i = 0 ∨ i = 1 := by simp only [List.length_cons, List.length_nil] at right; omega
      rcases cases with rfl | rfl <;> simp [List.getElem_take, List.getElem_drop]
  unfold staticBE16 authSize
  rw [BitVec.add_assoc, show (21#64 : Addr) + 1#64 = 22#64 by decide, first, last, pair]
  let a := bytes[21].toBitVec
  let b := bytes[22].toBitVec
  change (a.setWidth 64 <<< 8 ||| b.setWidth 64).toNat =
    EthLibPacket.Base.ByteOrder.ofBE [bytes[21], bytes[22]]
  have concat : a.setWidth 64 <<< 8 ||| b.setWidth 64 = (a ++ b).setWidth 64 :=
    (BitVec.setWidth_append_eq_shiftLeft_setWidth_or (b := a) (b' := b) (w'' := 64)).symm
  rw [concat, BitVec.toNat_setWidth_of_le (by decide), BitVec.toNat_append,
    EthLibPacket.Base.ByteOrder.ofBE_eq_foldl]
  simp only [a, b, UInt8.toNat_toBitVec, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
  have small : bytes[22].toNat < 2^8 := (bytes[22].toBitVec).isLt
  rw [← Nat.shiftLeft_add_eq_or_of_lt small, Nat.shiftLeft_eq, Nat.mul_comm]


theorem length_keep (s : CPU) (r : Reg) (n5 : r ≠ 5) (n6 : r ≠ 6) (n24 : r ≠ 24) :
    (loadAuthSize s).reg r = s.reg r := by
  by_cases z : r = 0
  · subst r; rfl
  simp only [loadAuthSize, staticBE16Instructions, run, List.foldl_cons, List.foldl_nil,
    Instruction.step, reg_put, reg_advance, if_neg z, if_neg n5, if_neg n6, if_neg n24]

theorem read_auth_length (entry : Entry linked initial packet node)
    (fields : Fields packet node iv plain flag nonce)
    (state : StaticReady linked initial packet iv plain flag nonce s)
    (pc : s.pc = linkedAddress linked + 236#64) :
    LogicalLocalPath linked (linkedAddress linked) s authSizeSites (loadAuthSize s) ∧
    StaticReady linked initial packet iv plain flag nonce (loadAuthSize s) ∧
    (loadAuthSize s).pc = linkedAddress linked + 250#64 ∧
    ((loadAuthSize s).reg 24).toNat = authSize plain := by
  obtain ⟨run, atNext⟩ := load_auth_size_executed pc (state.live.loaded entry)
    ((sameExec state.live.rights _ _).trans entry.wrapperExec)
    (by rw [state.clear]; exact byte_granted (s := s) (clear_read (i := 21) entry state.live (by decide)))
    (by rw [state.clear]; exact byte_granted (s := s) (clear_read (i := 22) entry state.live (by decide)))
  obtain ⟨len, mem⟩ := load_auth_size_shape s
  refine ⟨run, state.readonly mem ?_, atNext, ?_⟩
  · intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply length_keep <;> decide
  · rw [len, state.clear]
    exact auth_length (s := s) fields.range.1 state.plainBytes

end Discv5.PacketDecode.RISCV64
