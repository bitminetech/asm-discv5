import ImportedProofs.Discv5PacketDecode.RISCV64.LoadSpace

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
open Discv5.Reseed.RISCV64 (readView)
open Discv5.LoadBE.RISCV64 (LinuxBoundary LoadedImage textRegion byteLoan)

theorem reach_load (entry : Entry linked initial packet node)
    (env : Deployment layout ordinary placement linked initial packet start)
    (platform : LoadPlatform layout ordinary linked initial start)
    (before : Reached plan linked initial packet start s log)
    (state : AuthState linked initial packet iv 1 nonce data assoc s)
    (size : data.length = 24)
    (pc : s.pc = callPC linked loadBESite)
    (src : s.reg 10#5 = authBase initial + 16#64) (count : s.reg 11#5 = 8#64) :
    ∃ out, Reached plan linked initial packet start out (log ++ [.load (authBase initial + 16#64)]) ∧ AuthState linked initial packet iv 1 nonce data assoc out ∧
      out.mem = s.mem ∧ out.pc = linkedAddress linked + 414#64 ∧
      out.reg 10 = (whoSequence data).toBitVec := by
  obtain ⟨tick, m, previous, cursor⟩ := before.execution
  obtain ⟨ready, hop, view, sys, frame, effects, fetch⟩ := load_be_enter env.platform pc
    (state.live.loaded entry) ((sameExec state.live.rights _ _).trans entry.wrapperExec)
    cursor.view cursor.system state.live.rights cursor.physical (plan tick)
  have system := cursor.system.trans sys
  have physical := cursor.physical.trans frame
  have input (i : Nat) (h : i < 8) :
      s.mem.canRead (s.reg 10#5 + BitVec.ofNat 64 i) 1 = true := by
    rw [src, BitVec.add_assoc]
    have read := auth_read entry state (16 + i) (by omega)
    rw [BitVec.ofNat_add] at read
    exact read
  obtain ⟨final, body, after, stable, ram, back, mem, value, grant⟩ :=
    load_be_invoke view count (by change (s.reg 2).toNat % 16 = 0; rw [state.live.stack]; exact frame_aligned entry)
      (by rw [src]; exact sequence_valid entry) (load_text platform state.live)
      (fun offset width h => (sameExec state.live.rights _ _).trans (platform.exec _ _ h))
      input (load_continuation env) (by rw [src]; exact platform.ram _ (loadBEEntered linked s) system physical view)
      env.platform system state.live.rights physical (ticks plan (tick+1) 60) (ticks_length _ _ _)
  have edge : Edge layout ordinary linked loadBESite s m ready (plan tick) :=
    ⟨loadBEEdge, load_be_edge linked, pc, hop, fetch, effects⟩
  obtain ⟨op, jal⟩ := edge.segment entry cursor.view
  let out := loadBEEnding (loadBEEntered linked s) loadBEPlan
  have kept : Fixed s out := by
    intro r other
    rcases other with rfl|rfl <;>
      exact (load_be_preserves _ _ _ (by decide) (by decide) (by decide) (by decide)).trans
        (entered_reg linked loadBESite s _ (by decide))
  have call : Run plan linked initial packet tick m s [.load (s.reg 10)] (tick + 61) final out := by
    refine .single ⟨cursor.view, after, kept, .load ⟨src, count⟩ edge body grant,
      _, jal.append (load_segment entry.back body), ?_⟩
    rw [List.length_append, List.length_map, load_be_plan_count]; rfl
  obtain ⟨next, pos, number⟩ := sequence_return (layout := layout) state size src rfl mem back value
  have reached := previous.join call
  have addr : s.reg 10 = authBase initial + 16#64 := src
  rw [addr] at reached
  exact ⟨out, ⟨_, _, reached, after, system.trans stable, physical.trans ram⟩,
    next, mem, pos, number⟩

end Discv5.PacketDecode.RISCV64
