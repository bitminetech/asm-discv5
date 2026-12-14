import ImportedProofs.Discv5PacketDecode.RISCV64.ReachMove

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
theorem reach_handshake_fields (entry : Entry linked initial packet node)
    (env : Deployment layout ordinary placement linked initial packet start)
    (before : Reached plan linked initial packet start s log)
    (state : AuthState linked initial packet iv 2 nonce data assoc s) (fit : handshakeFits data)
    (desc : RecordDescriptor initial s (data.length - 131))
    (pc : s.pc = linkedAddress linked + 474#64) :
    ∃ out, Reached plan linked initial packet start out (fieldsScript linked (places initial) log data) ∧ AuthState linked initial packet iv 2 nonce data assoc out ∧
      HandshakeFields initial out data ∧ out.pc = linkedAddress linked + 520#64 := by
  obtain ⟨id, sig, key⟩ := handshake_moves fit
  obtain ⟨idLength, sigLength, keyLength, _⟩ := handshake_field_lengths fit
  obtain ⟨_, first, sender, r1, _, a, p1⟩ := reach_move entry env before state desc id (by omega) pc
  obtain ⟨_, second, signed, r2, ws, b, p2⟩ := reach_move entry env first sender r1 sig (by omega) p1
  obtain ⟨out, third, last, r3, wk, c, p3⟩ := reach_move entry env second signed r2 key (by omega) p2
  have hold := ws.bytes (by omega) 40 (by omega) (by omega) a
  exact ⟨out, third, last, ⟨wk.bytes (by omega) 40 (by omega) (by omega) hold,
    wk.bytes (plain := (data.drop 34).take 64) (by omega) 96 (by omega) (by omega) b, c, r3⟩, p3⟩

theorem reach_handshake (entry : Entry linked initial packet node)
    (env : Deployment layout ordinary placement linked initial packet start)
    (before : Reached plan linked initial packet start s log)
    (state : AuthState linked initial packet iv 2 nonce data assoc s) (record : RecordDescriptor initial s 0)
    (pc : s.pc = linkedAddress linked + 426#64) :
    Finished plan linked initial packet start (authReference iv 2 nonce data assoc)
      (handshakeScript linked (places initial) log data) := by
  obtain ⟨q, body, good | bad⟩ := handshake_stage entry state pc
  · obtain ⟨fit, checked, mem, pos, count⟩ := good
    have startPath := before.block entry env state.live.rights body (state.live.atAuth state.src) (checked_handshake _)
    have still : RecordDescriptor initial q 0 := by unfold RecordDescriptor; rw [mem]; exact record
    obtain ⟨store, ready, updated, p⟩ := record_length entry checked pos count still
    have first := startPath.block entry env checked.live.rights store checked.live.atFrame checked_record_length
    obtain ⟨u, path, later, fields, p'⟩ := reach_handshake_fields entry env first ready fit updated p
    obtain ⟨setup, args, values, call⟩ := handshake_record_args entry later fit p' fields
    have loaded := path.block entry env later.live.rights setup later.live.atFrame checked_record_args
    generalize recordCopyArgs u = v at loaded args values call
    have bound := fit.2.2.2
    have space := auth_space (n := (data.drop 131).length) entry 131 224
      (by rw [List.length_drop]; omega) (by rw [List.length_drop]; omega)
    obtain ⟨_, done, copy, _⟩ := loaded.header entry env args.live call space (by decide)
    obtain ⟨_, finish, result⟩ := handshake_result entry args fit values copy
    unfold handshakeScript
    rw [if_pos fit]
    exact (done.block entry env copy.live.rights finish copy.live.atFrame checked_accept).success result
  · have failed : ¬ handshakeFits data := by
      intro ok
      have result := bad.2
      rw [authReference, v4_handshake_fields, if_pos ok] at result
      obtain ⟨_, valid, _⟩ := vectorOf_exists (handshake_field_lengths ok).1
      simp [valid] at result
    unfold handshakeScript
    rw [if_neg failed]
    exact (before.block entry env state.live.rights body (state.live.atAuth state.src) (checked_handshake _)).invalid bad.1 bad.2

end Discv5.PacketDecode.RISCV64
