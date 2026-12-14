import ImportedProofs.Discv5PacketDecode.RISCV64.PublicScript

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

variable {plan : Timeline layout ordinary} {tick : Nat} {stop : Addr}
  {last final : RegisterMachine} {peer : Option (PeerWrite layout ordinary)}
  {peers : List (Option (PeerWrite layout ordinary))} {ops : List instruction} {sites' : List Site}

variable {trace : List Observation} {more : List instruction} {u : CPU}

variable {loc : Locations} {log : Script} {data plain : List UInt8} {flag : UInt8}
set_option maxHeartbeats 2000000
attribute [local irreducible] wrapper cipherGroups

theorem cost_single (e : Observation) : cost [e] = e.cost := by simp [cost]

theorem wrapper_cost (linked : LinkedImage) (loc : Locations) (phase : Stage) (body : List Site) :
    (wrapper linked loc phase body).cost = body.length := by unfold wrapper; rfl

theorem fields_bound (linked : LinkedImage) (loc : Locations) (data : List UInt8) (log : Script) :
    cost (fieldsScript linked loc log data) ≤ cost log + 1200 := by
  have := (checked_move .sender).2
  have := (checked_move .signature).2
  have := (checked_move .ephemeral).2
  simp only [fieldsScript, moveScript, appendHeader, cost_append, cost_single, wrapper, Observation.cost, List.length_take]
  omega

theorem handshake_bound (linked : LinkedImage) (loc : Locations) (data : List UInt8) (log : Script) :
    cost (handshakeScript linked loc log data) ≤ cost log + 3800 := by
  have := (checked_handshake data).2
  have := checked_record_length.2
  have := checked_record_args.2
  have := checked_accept.2
  have bound := fields_bound linked loc data
    ((log ++ [wrapper linked loc .auth (handshakeSites data)]) ++ [wrapper linked loc .frame [sites7[3]]])
  unfold handshakeScript
  dsimp only
  split
  next fit =>
      have := fit.2.2.2
      simp only [appendHeader, cost_append, cost_single, wrapper, Observation.cost, List.length_drop] at bound ⊢
      omega
  · simp only [cost_append, cost_single, wrapper, Observation.cost]; omega

theorem tail_bound (linked : LinkedImage) (loc : Locations) (flag : UInt8) (data : List UInt8) (log : Script) :
    cost (tailScript linked loc log flag data) ≤ cost log + 3800 := by
  unfold tailScript
  split_ifs
  next message =>
      have := (checked_move .message).2
      have := checked_message.2
      simp only [messageScript, moveScript, appendHeader, cost_append, cost_single, wrapper, Observation.cost]
      omega
  · have := (checked_move .who).2
    have := checked_who.2
    have := checked_seq.2
    simp only [whoScript, moveScript, appendHeader, cost_append, cost_single, wrapper, Observation.cost, List.length_take]
    omega
  · exact handshake_bound _ _ _ _
  · have := checked_reject.2
    simp only [rejected, cost_append, cost_single, wrapper, Observation.cost]
    omega

end Discv5.PacketDecode.RISCV64
