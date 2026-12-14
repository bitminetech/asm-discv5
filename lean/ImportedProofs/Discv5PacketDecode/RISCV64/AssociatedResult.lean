import ImportedProofs.Discv5PacketDecode.RISCV64.AssociatedData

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

theorem associated_result (entry : Entry linked initial packet node)
    (fields : Fields packet node iv plain flag nonce)
    (state : StaticReady linked initial packet iv plain flag nonce s)
    (ok : ¬ badSize packet.bytes.size flag (authSize plain))
    (len : (s.reg 24).toNat = authSize plain)
    (desc : Descriptor s.mem (initial.reg 12 + 528#64) 536#64 (BitVec.ofNat 64 (39 + authSize plain)))
    (head : Bytes s.mem (initial.reg 12 + 552#64) iv.toList)
    (copy : HeaderCopied linked initial packet s t 324 568 (plain.take (23 + authSize plain))) :
    StaticReady linked initial packet iv plain flag nonce t ∧
    (t.reg 24).toNat = authSize plain ∧ t.pc = linkedAddress linked + 328#64 ∧
    HeaderList t.mem (initial.reg 12 + 528#64) 536 (iv.toList ++ plain.take (23 + authSize plain)) := by
  obtain ⟨fit, small⟩ := fields.accepted ok
  have bound : 568 + (plain.take (23 + authSize plain)).length ≤ 1064 := by rw [List.length_take]; omega
  have writes := copy.writes
  have next := state.written entry fields writes (by decide) bound copy.live
    (copy.keep 22 (by decide)) (copy.keep 23 (by decide))
  refine ⟨next, (congrArg BitVec.toNat (copy.keep 24 (by decide))).trans len, ?_, ?_, ?_⟩
  · rw [copy.returned, resumePC, callPC, BitVec.add_assoc]; rfl
  · rw [associated_size iv plain _ fit]
    exact writes.descriptor bound 528 (by decide) (by omega) desc
  · rw [BitVec.add_assoc, show (528#64 : Addr) + 24#64 = 552#64 by decide]
    refine Bytes.append (writes.bytes bound 552 ?_ ?_ head) ?_
    · rw [Vector.length_toList]; decide
    · rw [Vector.length_toList]; omega
    · rw [Vector.length_toList, BitVec.add_assoc]
      exact copy.copied

end Discv5.PacketDecode.RISCV64
