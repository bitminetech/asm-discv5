import ImportedProofs.Discv5PacketDecode.RISCV64.MessageResult
import ImportedProofs.Discv5PacketDecode.RISCV64.LoadBECall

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
variable {iv' : Block} {flag : UInt8} {nonce : Vector UInt8 12} {data assoc : List UInt8}
  {count : Nat}
open Discv5.Reseed.RISCV64 (readView)
open Discv5.LoadBE.RISCV64 (inputBytes)

theorem input_bytes {mem : Memory} {addr : Addr} (seen : Addr → Prop)
    (bytes : Bytes mem addr data) : inputBytes (readView mem seen seen) addr data.length = data := by
  induction data generalizing addr with
  | nil => rfl
  | cons b bs ih =>
    have head := bytes 0 (by simp)
    change mem.read8 (addr + 0#64) = b.toBitVec at head
    rw [BitVec.add_zero] at head
    have tail : Bytes mem (addr + 1#64) bs := by
      intro i h
      rw [BitVec.add_assoc, show (1#64 : Addr) = BitVec.ofNat 64 1 by rfl, ← BitVec.ofNat_add,
        Nat.add_comm 1]
      exact bytes (i + 1) (by simp [h])
    rw [List.length_cons, inputBytes, ih tail]
    change UInt8.ofBitVec (mem.read8 addr) :: bs = _
    rw [head]

def whoSequence (data : List UInt8) := UInt64.ofNat (EthLibPacket.Base.ByteOrder.ofBE (data.drop 16))

theorem sequence_value (state : AuthState linked initial packet iv 1 nonce data assoc s)
    (size : data.length = 24) (src : s.reg 10#5 = authBase initial + 16#64)
    (value : (t.reg 10#5).toNat =
      Discv5.LoadBE.reference (inputBytes (readView s.mem layout.observed layout.observed) (s.reg 10#5) 8)) :
    t.reg 10 = (whoSequence data).toBitVec := by
  have length : (data.drop 16).length = 8 := by rw [List.length_drop, size]
  have bytes := bytes_slice (s := s) state.input 16 (data.drop 16).length
  rw [List.take_length] at bytes
  have input := input_bytes layout.observed bytes
  rw [length] at input
  rw [src, input, Discv5.LoadBE.reference, EthLib.Base.ByteOrder.ofBE_eq_foldl] at value
  rw [whoSequence, sequence_matches_big_endian, ← value, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

theorem sequence_setup (entry : Entry linked initial packet node)
    (state : AuthState linked initial packet iv 1 nonce data assoc s)
    (pc : s.pc = linkedAddress linked + 404#64) :
    let q := sequenceArgs s
    LogicalLocalPath linked (linkedAddress linked) s sequenceSites q ∧
    AuthState linked initial packet iv 1 nonce data assoc q ∧ q.mem = s.mem ∧
    q.pc = callPC linked loadBESite ∧ q.reg 10#5 = authBase initial + 16#64 ∧ q.reg 11#5 = 8#64 := by
  obtain ⟨path, pos⟩ := sequence_args_executed pc (state.live.loaded entry)
    ((sameExec state.live.rights _ _).trans entry.wrapperExec)
  obtain ⟨src, count, mem, same⟩ := sequence_args_shape s
  rw [state.src] at src
  refine ⟨path, state.readonly mem ?_, mem, pos, src, count⟩
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> apply same <;> decide

end Discv5.PacketDecode.RISCV64
