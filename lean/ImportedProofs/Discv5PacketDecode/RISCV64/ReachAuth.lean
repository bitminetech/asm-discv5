import ImportedProofs.Discv5PacketDecode.RISCV64.ReachStatic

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
variable {plain : List UInt8} {flag : UInt8} {nonce : Vector UInt8 12}

theorem reach_auth (entry : Entry linked initial packet node)
    (env : Deployment layout ordinary placement linked initial packet start)
    (before : Reached plan linked initial packet start s log)
    (fixed : AfterStatic linked initial packet node iv plain flag nonce s) :
    ∃ out, Reached plan linked initial packet start out (authScript linked (places initial) plain flag log) ∧
      AuthState linked initial packet iv flag nonce (authBytes plain) (associatedBytes iv plain) out ∧
      RecordDescriptor initial out 0 ∧
      out.pc = linkedAddress linked + BitVec.ofNat 64 (authTarget flag (authBytes plain).length) := by
  obtain ⟨fields, state, len, pc, good⟩ := fixed
  obtain ⟨prep, args, size, call, desc⟩ := associated_setup entry fields state pc len
  have prepared := before.block entry env state.live.rights prep state.live.atFrame checked_assoc_iv
  generalize associatedIvArgs s = q at prepared args size call desc
  have firstSpace : CopySpace linked initial packet (initial.reg 12) (initial.reg 12 + 552#64) iv.toList.length := by
    rw [Vector.length_toList]; exact associated_iv_space entry
  obtain ⟨u, copied, result, advanced⟩ := prepared.header entry env args.live call firstSpace (by decide)
  rw [Vector.length_toList] at copied
  obtain ⟨loadData, ready, count, second, descriptor, head⟩ :=
    associated_data_setup entry fields args good size desc result advanced
  have readyPath := copied.block entry env result.live.rights loadData result.live.atFrame checked_assoc_data
  generalize associatedDataArgs u = v at readyPath ready count second descriptor head
  have enough := (fields.accepted good).2
  have space := clear_to_header (n := (plain.take (23 + authSize plain)).length) entry 0 568
    (by rw [List.length_take]; omega) (by rw [List.length_take]; omega)
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at space
  obtain ⟨w, path, body, _⟩ := readyPath.header entry env ready.live second space (by decide)
  obtain ⟨valid, width, pos, assoc⟩ := associated_result entry fields ready good count descriptor head body
  obtain ⟨init, auth, record, branch⟩ := record_setup entry fields valid good width pos assoc
  have initialized := path.block entry env valid.live.rights init valid.live.atFrame checked_record_init
  generalize recordInit w = x at initialized auth record branch
  obtain ⟨out, steps, after, kept, atTarget⟩ := auth_branch entry auth record branch
  exact ⟨out, initialized.block entry env auth.live.rights steps auth.live.atFrame (checked_dispatch _ _), after, kept, atTarget⟩

end Discv5.PacketDecode.RISCV64
