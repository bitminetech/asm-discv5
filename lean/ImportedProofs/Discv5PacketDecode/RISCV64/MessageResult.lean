import ImportedProofs.Discv5PacketDecode.RISCV64.AuthReturn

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
theorem message_move (length : data.length = 32) :
    AuthMove .message data data 40 0 := by
  refine ⟨rfl, rfl, ?_, ?_, by decide, by omega⟩
  · rw [length]; rfl
  · simp

theorem message_result (entry : Entry linked initial packet node)
    (state : AuthState linked initial packet iv 0 nonce data assoc s)
    (record : RecordDescriptor initial s 0)
    (length : data.length = 32)
    (copy : HeaderCopied linked initial packet s t 374 40 data) :
    ∃ out, LogicalLocalPath linked (linkedAddress linked) t (finishSites .message) out ∧
      Success initial t out (authReference iv 0 nonce data assoc) := by
  have move := message_move length
  have next := move.copied entry state copy
  have desc := move.keep_record copy record
  have pc : t.pc = linkedAddress linked + 378#64 := by
    rw [copy.returned, resumePC, callPC, BitVec.add_assoc]; rfl
  obtain ⟨out, path, ret⟩ := auth_finish .message entry next.live pc
  obtain ⟨id, decode, bytes⟩ := vectorOf_exists length
  have ref : authReference iv 0 nonce data assoc = some ⟨iv, nonce, .message id, assoc⟩ := by
    rw [authReference, v4_message, decode]; rfl
  refine ⟨out, path, accepted_header ret ref (next.output rfl ?_ desc.empty)⟩
  change Bytes t.mem (initial.reg 12 + 40#64) id.toList
  rw [bytes]
  exact copy.copied

theorem who_move (length : data.length = 24) :
    AuthMove .who data (data.take 16) 72 0 := by
  have fit : (data.take 16).length = 16 := by rw [List.length_take, length]; decide
  refine ⟨rfl, rfl, ?_, ?_, by decide, by omega⟩
  · rw [fit]; rfl
  · rw [fit, List.drop_zero]

end Discv5.PacketDecode.RISCV64
