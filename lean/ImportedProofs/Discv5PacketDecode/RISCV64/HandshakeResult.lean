import ImportedProofs.Discv5PacketDecode.RISCV64.HandshakeFields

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
theorem handshake_result (entry : Entry linked initial packet node)
    (state : AuthState linked initial packet iv 2 nonce data assoc s)
    (fit : handshakeFits data) (values : HandshakeFields initial s data)
    (copy : HeaderCopied linked initial packet s t 532 224 (data.drop 131)) :
    ∃ block out, LogicalLocalPath linked (linkedAddress linked) t block out ∧
      Success initial t out (authReference iv 2 nonce data assoc) := by
  obtain ⟨next, idBytes, signature, key, record⟩ := handshake_copied entry state fit values copy
  obtain ⟨id, valid, bytes⟩ := vectorOf_exists (handshake_field_lengths fit).1
  let auth := Authdata.handshake id ⟨(signatureBytes data).toArray⟩ ⟨(ephemeralBytes data).toArray⟩
    ⟨(data.drop 131).toArray⟩
  have ref : authReference iv 2 nonce data assoc = some ⟨iv, nonce, auth, assoc⟩ := by
    rw [authReference, v4_handshake_fields, if_pos fit, valid]; rfl
  have pc : t.pc = linkedAddress linked + 536#64 := by
    rw [copy.returned, resumePC, callPC, BitVec.add_assoc]; rfl
  obtain ⟨out, path, ret⟩ := accept_return entry next.live pc
  refine ⟨_, out, path, accepted_header ret ref (next.output rfl ?_ trivial)⟩
  simp only [auth, authEncoding, bytes]
  exact ⟨idBytes, signature, key, record.encoded⟩

end Discv5.PacketDecode.RISCV64
