import ImportedProofs.Discv5PacketDecode.RISCV64.Outcome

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

structure AfterStatic (linked : LinkedImage) (initial : CPU) (packet : ByteList) (node : NodeId)
    (iv : Block) (plain : List UInt8) (flag : UInt8) (nonce : Vector UInt8 12) (s : CPU) : Prop where
  fields : Fields packet node iv plain flag nonce
  state : StaticReady linked initial packet iv plain flag nonce s
  count : (s.reg 24).toNat = authSize plain
  pc : s.pc = linkedAddress linked + 280#64
  size : ¬ badSize packet.bytes.size flag (authSize plain)

theorem reach_static (entry : Entry linked initial packet node)
    (env : Deployment layout ordinary placement linked initial packet start)
    (before : Reached plan linked initial packet start s log) (live : Live linked initial packet s)
    (fields : Fields packet node iv plain flag nonce)
    (pc : s.pc = linkedAddress linked + 214#64) (clear : s.reg 22 = clearBase initial)
    (bytes : Bytes s.mem (clearBase initial) plain) (vector : Bytes s.mem (initial.reg 12) iv.toList) :
    Finished plan linked initial packet start (reference node packet.bytes)
      (if badSize packet.bytes.size flag (authSize plain) then envelopeScript linked (places initial) packet plain flag log
        else remainder linked (places initial) plain flag (envelopeScript linked (places initial) packet plain flag log)) ∨
      ∃ out, Reached plan linked initial packet start out (envelopeScript linked (places initial) packet plain flag log) ∧ AfterStatic linked initial packet node iv plain flag nonce out := by
  obtain ⟨path, setup⟩ := nonce_setup entry fields live pc clear bytes vector
  have ran := before.block entry env live.rights path (live.atClear clear) checked_nonce
  generalize nonceArgs s = q at setup ran
  have space := clear_to_header (n := nonce.toList.length) entry 9 16
    (by rw [Vector.length_toList]; decide) (by rw [Vector.length_toList]; decide)
  obtain ⟨_, copied, result, _⟩ := ran.header entry env setup.live setup.args space (by decide)
  rw [Vector.length_toList] at copied
  obtain ⟨next, pos⟩ := setup.done entry fields result
  obtain ⟨out, rest, bad | good⟩ := envelope_check entry fields next pos
  · rw [if_pos bad.2.2]
    exact .inl ((copied.block entry env next.live.rights rest (next.live.atClear next.clear) (checked_envelope _ _ _)).invalid bad.1 bad.2.1)
  · exact .inr ⟨out, copied.block entry env next.live.rights rest (next.live.atClear next.clear) (checked_envelope _ _ _),
      fields, good.1, good.2.1, good.2.2.1, good.2.2.2⟩

theorem reach_front (entry : Entry linked initial packet node)
    (env : Deployment layout ordinary placement linked initial packet start)
    (plan : Timeline layout ordinary) :
    Finished plan linked initial packet start (reference node packet.bytes) (script linked (places initial) packet node) ∨
      ∃ out iv plain flag nonce log, Reached plan linked initial packet start out log ∧
        AfterStatic linked initial packet node iv plain flag nonce out ∧
        script linked (places initial) packet node = remainder linked (places initial) plain flag log := by
  by_cases size : 63 ≤ packet.bytes.size ∧ packet.bytes.size ≤ 1280
  · rw [script, dif_pos size]
    dsimp only
    have large : 16 ≤ packet.bytes.size := by omega
    let vector := packetIV packet.bytes large
    obtain ⟨_, first, live, pc, encoded, header⟩ := reach_iv entry env size large plan
    obtain ⟨_, second, ready, pos, input, room, ctr⟩ := reach_mask entry env large first live pc encoded header
    obtain ⟨_, cipher, decoded, back, fixed, data⟩ :=
      reach_cipher entry env second ready (ctr_setup entry ready pos input room ctr)
    have length := (decoded_size node vector packet.bytes size.1).1
    obtain ⟨out, checks, next, mem, clear, good | bad⟩ := static_stage entry decoded back data
      (Nat.le_trans (by decide) length) vector
    · obtain ⟨flag, nonce, fields⟩ := fields_of_static (packet := packet) (node := node) size large
        (iv := vector) rfl rfl good.1 good.2.1
      have pre := cipher.block entry env decoded.rights checks decoded.atFrame (checked_static _ _)
      rw [inspectScript, if_pos (show staticValid _ from ⟨good.1, good.2.1⟩), fields.kind]
      dsimp only
      rcases reach_static entry env pre next fields good.2.2 clear (mem.symm ▸ data) (mem.symm ▸ fixed)
        with failed | ⟨q, path, state⟩
      · exact .inl failed
      · exact .inr ⟨q, vector, _, flag, nonce, _, path, state, if_neg state.size⟩
    · have rejected := (packet_reference node packet.bytes size large).trans bad.1
      rw [inspectScript, if_neg bad.2.1]
      exact .inl ((cipher.block entry env decoded.rights checks decoded.atFrame (checked_static _ _)).reject entry env next bad.2.2 rejected)
  · rw [script, dif_neg size]
    exact .inl (invalid_size entry env size plan)

end Discv5.PacketDecode.RISCV64
