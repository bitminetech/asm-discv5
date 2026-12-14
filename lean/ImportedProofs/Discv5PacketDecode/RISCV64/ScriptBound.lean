import ImportedProofs.Discv5PacketDecode.RISCV64.TailBound
import ImportedProofs.Discv5PacketDecode.RISCV64.NativeRun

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

theorem remainder_bound (linked : LinkedImage) (loc : Locations) (plain : List UInt8)
    (flag : UInt8) (log : Script) (size : authSize plain ≤ 473) :
    cost (remainder linked loc plain flag log) ≤ cost log + 7800 := by
  refine (tail_bound _ _ _ _ _).trans ?_
  have := checked_assoc_iv.2
  have := checked_assoc_data.2
  have := checked_record_init.2
  have := (checked_dispatch linked (flag.toBitVec.zeroExtend 64)).2
  simp only [authScript, appendHeader, cost_append, cost_single, wrapper, Observation.cost, List.length_take]
  omega

theorem inspect_bound (linked : LinkedImage) (loc : Locations) (packet : ByteList)
    (plain : List UInt8) (log : Script) :
    cost (inspectScript linked loc packet plain log) ≤ cost log + 8200 := by
  have := (checked_static linked plain).2
  have := checked_nonce.2
  have := checked_reject.2
  have := (checked_envelope packet.bytes.size ((plain[8]?).getD 0) (authSize plain)).2
  unfold inspectScript
  dsimp only
  split_ifs
  · simp only [envelopeScript, appendHeader, cost_append, cost_single, wrapper, Observation.cost]
    omega
  next _ good =>
    have bound : authSize plain ≤ 473 := Nat.le_of_not_gt (fun h => good (.inr (.inr h)))
    refine (remainder_bound _ _ _ _ _ bound).trans ?_
    simp only [envelopeScript, appendHeader, cost_append, cost_single, wrapper, Observation.cost]
    omega
  · simp only [rejected, cost_append, cost_single, wrapper, Observation.cost]
    omega

theorem cipher_bound (ctx : Context layout ordinary placement linked initial packet node start)
    (size : 63 ≤ packet.bytes.size ∧ packet.bytes.size ≤ 1280) :
    (cipherGroups linked (places initial) packet node).length ≤ cipherBudget := by
  let plan : Timeline layout ordinary := fun _ => none
  have large : 16 ≤ packet.bytes.size := by omega
  obtain ⟨_, first, live, pc, encoded, header⟩ := reach_iv ctx.entry ctx.env size large plan
  obtain ⟨s, second, ready, pos, input, room, ctr⟩ :=
    reach_mask ctx.entry ctx.env large first live pc encoded header
  have args := ctr_setup ctx.entry ready pos input room ctr
  generalize ctrArgs s = t at args
  obtain ⟨tick, m, _, cursor⟩ := second.execution
  obtain ⟨_, _, _, _, _, ran⟩ :=
    mask_cipher ctx.entry ready args (fun p => (ctx.env.observed p).mp) ctx.env.platform cursor.view
      cursor.system cursor.physical 0 (ticks plan tick (ctrArgsSites linked).length)
      (ticks_length _ _ _) none (ticks plan 0 (maskEvents linked t).length) (ticks_length _ _ _)
  have shown := args.visible ctx.entry
  rw [shown.groups]
  exact shown.bound ran.bound

def budget := 12300 + cipherBudget

theorem script_bound (ctx : Context layout ordinary placement linked initial packet node start) :
    cost (script linked (places initial) packet node) ≤ budget := by
  unfold script budget
  split
  next good =>
    refine (inspect_bound _ _ _ _ _).trans ?_
    have := cipher_bound ctx good
    have := (checked_cipher linked).2
    have := (checked_iv linked packet.bytes.size).2
    have := (checked_mask linked packet.bytes.size).2
    simp only [cipherScript, maskScript, ivScript, cost_append, cost_single, wrapper, Observation.cost, mask_input_length]
    omega
  · have := (checked_invalid linked packet.bytes.size).2
    simp only [badScript, cost_single, wrapper_cost]
    omega

theorem FullRun.bounded (ctx : Context layout ordinary placement linked initial packet node start)
    (full : FullRun plan linked initial packet node start ops final trace t) :
    ops.length ≤ budget := by
  rw [full.length, full.expected]
  exact script_bound ctx

end Discv5.PacketDecode.RISCV64
