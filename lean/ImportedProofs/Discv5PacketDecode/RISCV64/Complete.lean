import ImportedProofs.Discv5PacketDecode.RISCV64.ReachWho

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

theorem reach_dispatch (entry : Entry linked initial packet node)
    (env : Deployment layout ordinary placement linked initial packet start)
    (platform : LoadPlatform layout ordinary linked initial start)
    (before : Reached plan linked initial packet start s log)
    (state : AuthState linked initial packet iv flag nonce data assoc s)
    (record : RecordDescriptor initial s 0)
    (pc : s.pc = linkedAddress linked + BitVec.ofNat 64 (authTarget flag data.length)) :
    Finished plan linked initial packet start (authReference iv flag nonce data assoc)
      (tailScript linked (places initial) log flag data) := by
  by_cases message : flag = 0 ∧ data.length = 32
  · rw [tailScript, if_pos message]
    obtain ⟨rfl, h⟩ := message
    rw [show authTarget 0 data.length = 364 by simp [authTarget,h]] at pc
    exact reach_message entry env before state record h pc
  by_cases who : flag = 1 ∧ data.length = 24
  · rw [tailScript, if_neg message, if_pos who]
    obtain ⟨rfl, h⟩ := who
    rw [show authTarget 1 data.length = 392 by simp [authTarget,h]] at pc
    exact reach_who entry env platform before state record h pc
  by_cases handshake : flag = 2
  · rw [tailScript, if_neg message, if_neg who, if_pos handshake]
    subst flag
    rw [show authTarget 2 data.length = 426 by simp [authTarget]] at pc
    exact reach_handshake entry env before state record pc
  have bad : authTarget flag data.length = 540 := by
    unfold authTarget
    split_ifs <;> first | rfl | solve_by_elim
  rw [bad] at pc
  rw [tailScript, if_neg message, if_neg who, if_neg handshake]
  apply before.reject entry env state.live pc
  rw [authReference, bad_target bad]; rfl

theorem complete (entry : Entry linked initial packet node)
    (env : Deployment layout ordinary placement linked initial packet start)
    (platform : LoadPlatform layout ordinary linked initial start)
    (plan : Timeline layout ordinary) :
    Finished plan linked initial packet start (reference node packet.bytes) (script linked (places initial) packet node) := by
  rcases reach_front entry env plan with done | ⟨_, _, _, _, _, _, before, fixed, expected⟩
  · exact done
  obtain ⟨_, reached, state, desc, pc⟩ := reach_auth entry env before fixed
  rw [fixed.fields.auth fixed.size, expected]
  exact reach_dispatch entry env platform reached state desc pc

end Discv5.PacketDecode.RISCV64
