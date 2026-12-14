import ImportedProofs.Discv5PacketDecode.RISCV64.HandshakeKeep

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

theorem auth_read (entry : Entry linked initial packet node)
    (state : AuthState linked initial packet iv flag nonce data assoc s)
    (i : Nat) (within : i < data.length) :
    s.mem.canRead (authBase initial + BitVec.ofNat 64 i) 1 = true := by
  have size := state.dataBound
  rw [authBase, BitVec.add_assoc, show (23#64 : Addr) = BitVec.ofNat 64 23 by rfl, ← BitVec.ofNat_add]
  exact clear_read entry state.live (by omega)

theorem handshake_min (entry : Entry linked initial packet node)
    (state : AuthState linked initial packet iv 2 nonce data assoc s)
    (pc : s.pc = linkedAddress linked + 426#64) :
    let out := minimumHandshake s
    LogicalLocalPath linked (linkedAddress linked) s handshakePrefixSites out ∧
    AuthState linked initial packet iv 2 nonce data assoc out ∧ out.mem = s.mem ∧
    out.pc = linkedAddress linked + (if data.length < 131 then 540#64 else 434#64) := by
  obtain ⟨run, next, mem⟩ := minimum_handshake_executed pc (state.live.loaded entry)
    ((sameExec state.live.rights _ _).trans entry.wrapperExec)
  have count : (s.reg 24#5).toNat = data.length := state.len
  rw [count] at next
  exact ⟨run, state.readonly mem (minimum_keep s), mem, next⟩

theorem handshake_field (kind : HandshakeSize) (entry : Entry linked initial packet node)
    (state : AuthState linked initial packet iv 2 nonce data assoc s)
    (pc : s.pc = linkedAddress linked + BitVec.ofNat 64 kind.start)
    (i : Nat) (pos : kind.offset = BitVec.ofNat 64 i) (fit : i < data.length)
    (width : UInt8) (correct : kind.expected = width.toBitVec.zeroExtend 64) :
    let out := checkHandshakeSize kind s
    LogicalLocalPath linked (linkedAddress linked) s kind.block out ∧
    AuthState linked initial packet iv 2 nonce data assoc out ∧ out.mem = s.mem ∧
    out.pc = linkedAddress linked + (if data[i]? = some width then BitVec.ofNat 64 (kind.start + 12)
      else 540#64) := by
  obtain ⟨run, next, mem⟩ := handshake_size_executed kind pc (state.live.loaded entry)
    ((sameExec state.live.rights _ _).trans entry.wrapperExec)
    (by rw [state.src, pos]; exact byte_granted (s := s) (auth_read entry state i fit))
  rw [state.src, pos, state.input i fit, correct] at next
  refine ⟨run, state.readonly mem (check_size_keep kind s), mem, ?_⟩
  simp only [next, flag_iff, List.getElem?_eq_getElem fit, Option.some.injEq]

theorem handshake_limit (entry : Entry linked initial packet node)
    (state : AuthState linked initial packet iv 2 nonce data assoc s)
    (pc : s.pc = linkedAddress linked + 458#64) (minimum : 131 ≤ data.length) :
    let out := recordLimit s
    LogicalLocalPath linked (linkedAddress linked) s (sites7.take 3) out ∧
    AuthState linked initial packet iv 2 nonce data assoc out ∧ out.mem = s.mem ∧
    out.reg 5 = BitVec.ofNat 64 (data.length - 131) ∧
    out.pc = linkedAddress linked + (if data.length ≤ 431 then 470#64 else 540#64) := by
  obtain ⟨path, next, remaining, mem⟩ := record_limit_executed pc (state.live.loaded entry)
    ((sameExec state.live.rights _ _).trans entry.wrapperExec)
  have len : (s.reg 24#5).toNat = data.length := state.len
  have enough : (131#64).toNat ≤ (s.reg 24#5).toNat := by rw [len]; exact minimum
  have count : (s.reg 24#5 - 131#64).toNat = data.length - 131 := by
    rw [BitVec.toNat_sub_of_le enough, len]; rfl
  refine ⟨path, state.readonly mem (record_limit_keep s), mem, ?_, ?_⟩
  · rw [remaining, ← count, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · rw [next, count]
    split <;> split <;> first | rfl | omega

end Discv5.PacketDecode.RISCV64
