import ImportedProofs.Discv5PacketDecode.RISCV64.ReachMask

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


open EthLibPacket.Networking.Discv5 (mask)

theorem replay_view (entry : Entry linked initial packet node) (env : Deployment layout ordinary placement linked initial packet start)
    (cursor : Cursor layout ordinary start m s) (same : SamePermission initial s)
    (path : LogicalLocalPath linked (linkedAddress linked) s sites' t)
    (ran : ScheduledLocal layout ordinary linked (linkedAddress linked) m (ticks plan tick sites'.length)
      sites' (wrapperObservations s sites') final) : VirtualState layout final t := by
  obtain ⟨_, other, view, _, _⟩ := path.scheduled env.platform cursor.view cursor.system same
    cursor.physical (ticks plan tick sites'.length) (ticks_length _ _ _)
  have a := (scheduled_prefix entry.back ran).1.native
  have b := (scheduled_prefix entry.back other).1.native
  rw [(a.deterministic b).2]
  exact view

theorem reach_cipher (entry : Entry linked initial packet node)
    (env : Deployment layout ordinary placement linked initial packet start)
    (before : Reached plan linked initial packet start s log)
    (live : Live linked initial packet s)
    (args : CtrSetup linked initial packet node iv s t) :
    ∃ out, Reached plan linked initial packet start out (cipherScript linked (places initial) packet node log) ∧ Live linked initial packet out ∧
      out.pc = resumePC linked ctrSite ∧ Bytes out.mem (initial.reg 12) iv.toList ∧
      Bytes out.mem (clearBase initial) (mask node iv (masked packet.bytes)) := by
  obtain ⟨tick, m, previous, cursor⟩ := before.execution
  let cut := tick + (ctrArgsSites linked).length
  obtain ⟨mid, ready, final, ops, out, ran⟩ :=
    mask_cipher entry live args (fun p => (env.observed p).mp) env.platform cursor.view
      cursor.system cursor.physical (cut+1) (ticks plan tick (ctrArgsSites linked).length)
      (ticks_length _ _ _) (plan cut) (ticks plan (cut+1) (maskEvents linked t).length) (ticks_length _ _ _)
  have midView := replay_view entry env cursor live.rights args.path ran.locals
  have setup : Run plan linked initial packet tick m s
      [.wrapper (ctrArgsSites linked) (wrapperObservations s (ctrArgsSites linked))] cut mid t :=
    .single ⟨cursor.view, midView, args.path.fixed, .wrapper args.path ran.locals,
      _, scheduled_segment entry.back ran.locals, List.length_map _⟩
  have edge : Edge layout ordinary linked ctrSite t mid ready (plan cut) :=
    ⟨ctrEdge linked, ctr_edge linked, args.call, ran.edge, ran.fetch, ran.edgeEffects⟩
  obtain ⟨op, jal⟩ := edge.segment entry midView
  have body := ctr_segment entry.back ran.native ran.call
  let restored := restoreRights (ctrEntered linked t) out
  have kept : Fixed t restored := by
    intro r other
    exact (ran.kept r other).trans (entered_reg linked ctrSite t r (by rcases other with rfl|rfl <;> decide))
  have cipher : Run plan linked initial packet cut mid t [.cipher (maskEvents linked t)]
      (cut + (1 + (maskEvents linked t).length)) final restored := by
    refine .single ⟨midView, ran.view, kept, .cipher (ctr_entered_regs args.registers) edge
      ran.native ran.call ran.access, _, jal.append body, ?_⟩
    rw [List.length_append, ran.native.length.2]; rfl
  unfold cipherScript
  rw [wrapper_eq live.atFrame args.path (checked_cipher linked).1, (args.visible entry).groups]
  exact ⟨restored, ⟨_, _, (previous.join setup).join cipher, ran.view, ran.system, ran.physical⟩,
    ran.live entry args, ran.returned, ran.header entry args, clear_window (s := restored) (ran.decoded args)⟩

end Discv5.PacketDecode.RISCV64
