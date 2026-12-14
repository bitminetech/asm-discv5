import ImportedProofs.Discv5PacketDecode.RISCV64.ReachAuth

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
variable {stage : AuthCopyStage} {chunk : List UInt8} {dst off : Nat}

theorem auth_site (stage : AuthCopyStage) : stage.stop ∈ copySites := by cases stage <;> decide

theorem reach_move (entry : Entry linked initial packet node)
    (env : Deployment layout ordinary placement linked initial packet start)
    (before : Reached plan linked initial packet start s log)
    (state : AuthState linked initial packet iv flag nonce data assoc s)
    (record : RecordDescriptor initial s count)
    (move : AuthMove stage data chunk dst off)
    (fits : off + chunk.length ≤ 473)
    (pc : s.pc = linkedAddress linked + BitVec.ofNat 64 stage.start) :
    ∃ out, Reached plan linked initial packet start out (moveScript linked (places initial) log stage dst off chunk.length) ∧ AuthState linked initial packet iv flag nonce data assoc out ∧
      RecordDescriptor initial out count ∧
      HeaderWrites initial s out dst (dst + chunk.length) ∧
      Bytes out.mem (initial.reg 12 + BitVec.ofNat 64 dst) chunk ∧
      out.pc = linkedAddress linked + BitVec.ofNat 64 (stage.stop + 4) := by
  obtain ⟨path, next, args, mem⟩ := move.prepare entry state pc
  have prepared := before.block entry env state.live.rights path state.live.atFrame (checked_move stage)
  generalize stage.args s = q at prepared next args mem
  have space := auth_space entry off dst fits (move.upper.trans (by decide))
  obtain ⟨out, copied, copy, _⟩ := prepared.header entry env next.live args space (auth_site stage)
  have desc : RecordDescriptor initial q count := by unfold RecordDescriptor; rw [mem]; exact record
  refine ⟨out, copied, move.copied entry next copy, move.keep_record copy desc, ?_, copy.copied, ?_⟩
  · intro a outside
    rw [copy.writes a outside, mem]
  · rw [copy.returned, resumePC, callPC, BitVec.add_assoc, BitVec.ofNat_add]; rfl

theorem reach_message (entry : Entry linked initial packet node)
    (env : Deployment layout ordinary placement linked initial packet start)
    (before : Reached plan linked initial packet start s log)
    (state : AuthState linked initial packet iv 0 nonce data assoc s)
    (record : RecordDescriptor initial s 0)
    (size : data.length = 32) (pc : s.pc = linkedAddress linked + 364#64) :
    Finished plan linked initial packet start (authReference iv 0 nonce data assoc)
      (messageScript linked (places initial) log data) := by
  have move := message_move size
  obtain ⟨path, args, call, mem⟩ := move.prepare entry state pc
  have prepared := before.block entry env state.live.rights path state.live.atFrame (checked_move .message)
  generalize AuthCopyStage.message.args s = q at prepared args call mem
  obtain ⟨_, done, copy, _⟩ := prepared.header entry env args.live call
    (auth_space entry 0 40 (by omega) (by omega)) (by decide)
  have desc : RecordDescriptor initial q 0 := by unfold RecordDescriptor; rw [mem]; exact record
  obtain ⟨_, tail, result⟩ := message_result entry args desc size copy
  exact (done.block entry env copy.live.rights tail copy.live.atFrame checked_message).success result

end Discv5.PacketDecode.RISCV64
