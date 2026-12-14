import ImportedProofs.Discv5PacketDecode.RISCV64.ReachLoad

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

open Discv5.ChallengeNew.RISCV64 (NativePrefix ScopedPrefix peer_native_effects history_footprint)

variable {log : Script}
variable {plan : Timeline layout ordinary} {tick : Nat} {stop : Addr}
  {last final : RegisterMachine} {peer : Option (PeerWrite layout ordinary)}
  {peers : List (Option (PeerWrite layout ordinary))} {ops : List instruction} {sites' : List Site}

open EthLibPacket.Networking.Discv5 (Authdata PROTOCOL_ID mask)
variable {iv' : Block} {flag : UInt8} {nonce : Vector UInt8 12} {data assoc : List UInt8}
  {count : Nat}

theorem reach_who (entry : Entry linked initial packet node)
    (env : Deployment layout ordinary placement linked initial packet start)
    (platform : LoadPlatform layout ordinary linked initial start)
    (before : Reached plan linked initial packet start s log)
    (state : AuthState linked initial packet iv 1 nonce data assoc s)
    (record : RecordDescriptor initial s 0)
    (size : data.length = 24) (pc : s.pc = linkedAddress linked + 392#64) :
    Finished plan linked initial packet start (authReference iv 1 nonce data assoc)
      (whoScript linked (places initial) log data) := by
  obtain ⟨q, copied, next, desc, _, id, pos⟩ :=
    reach_move entry env before state record (who_move size)
      (by rw [List.length_take, size]; decide) pc
  obtain ⟨path, args, mem, call, src, count⟩ := sequence_setup entry next pos
  have prepared := copied.block entry env next.live.rights path next.live.atFrame checked_seq
  obtain ⟨out, done, loaded, same, returned, number⟩ :=
    reach_load entry env platform prepared args size call src count
  have back := same.trans mem
  have kept : RecordDescriptor initial out 0 := by unfold RecordDescriptor; rw [back]; exact desc
  obtain ⟨_, tail, result⟩ := who_result entry loaded kept size (by rw [back]; exact id)
    returned number
  exact (done.block entry env loaded.live.rights tail loaded.live.atFrame checked_who).success result

end Discv5.PacketDecode.RISCV64
