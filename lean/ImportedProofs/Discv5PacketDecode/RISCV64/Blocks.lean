import ImportedProofs.Discv5PacketDecode.RISCV64.Visible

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

set_option maxHeartbeats 7000000

def ValidBlock (phase : Stage) (body : List Site) : Prop :=
  checked phase.known body = true ∧ body.length ≤ 80

instance (phase : Stage) (body : List Site) : Decidable (ValidBlock phase body) := by
  unfold ValidBlock
  infer_instance

theorem checked_iv (linked : LinkedImage) (n : Nat) :
    ValidBlock .entry (initialIVSites linked n) := by
  unfold initialIVSites lengthSites guardSites
  split <;> cases linked <;> decide +kernel

theorem checked_invalid (linked : LinkedImage) (n : Nat) :
    ValidBlock .entry (invalidLengthSites linked n) := by
  unfold invalidLengthSites lengthSites guardSites
  split <;> cases linked <;> decide +kernel

theorem checked_mask (linked : LinkedImage) (n : Nat) :
    ValidBlock .frame (maskPreCopySites linked n) := by
  unfold maskPreCopySites clampSites
  split <;> cases linked <;> decide +kernel

theorem checked_cipher (linked : LinkedImage) :
    ValidBlock .frame (ctrArgsSites linked) := by
  cases linked <;> decide +kernel

theorem checked_nonce  :
    ValidBlock .clear (noncePrelude) := by
  decide +kernel

theorem checked_assoc_iv  :
    ValidBlock .frame (associatedIvSites) := by
  decide +kernel

theorem checked_assoc_data  :
    ValidBlock .frame (associatedDataSites) := by
  decide +kernel

theorem checked_record_init  :
    ValidBlock .frame (recordInitSites) := by
  decide +kernel

theorem checked_record_length  :
    ValidBlock .frame ([sites7[3]]) := by
  decide +kernel

theorem checked_record_args  :
    ValidBlock .frame (recordCopySites) := by
  decide +kernel

theorem checked_seq  :
    ValidBlock .frame (sequenceSites) := by
  decide +kernel

theorem checked_who  :
    ValidBlock .frame ([sites6[8]] ++ finishSites .who) := by
  decide +kernel

theorem checked_message  :
    ValidBlock .frame (finishSites .message) := by
  decide +kernel

theorem checked_accept  :
    ValidBlock .frame (acceptSites) := by
  decide +kernel

theorem checked_reject  :
    ValidBlock .frame (rejectSites) := by
  decide +kernel

theorem checked_move (stage : AuthCopyStage) :
    ValidBlock .frame (stage.block) := by
  cases stage <;> decide +kernel

theorem checked_handshake (data : List UInt8) :
    ValidBlock .auth (handshakeSites data) := by
  unfold handshakeSites handshakeGuards
  dsimp only
  split_ifs <;> decide +kernel

theorem checked_dispatch (linked : LinkedImage) (flag : Addr) :
    ValidBlock .frame (dispatchSites linked (dispatchSteps flag)) := by
  unfold dispatchSteps
  split_ifs <;> cases linked <;> decide +kernel

theorem checked_envelope (size : Nat) (flag : UInt8) (n : Nat) :
    ValidBlock .clear (envelopeSites size flag n) := by
  unfold envelopeSites envelopeBody checkSequence firstCheck
  dsimp only
  split_ifs <;> decide +kernel

end Discv5.PacketDecode.RISCV64
