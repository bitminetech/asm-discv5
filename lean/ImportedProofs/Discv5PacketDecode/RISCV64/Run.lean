import ImportedProofs.Discv5PacketDecode.RISCV64.Recording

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

variable {trace tail : List Observation} {next finish : Nat}
  {u : CPU} {event : Observation}

theorem Run.summary
    (run : Run plan linked initial packet tick m s trace finish final t) :
    VirtualState layout m s ∧ VirtualState layout final t ∧ Fixed s t ∧ finish = tick + cost trace ∧
      ∃ code, Segment plan (initial.reg 1) tick m code final ∧ code.length = cost trace := by
  induction run with
  | single step =>
    obtain ⟨code, segment, length⟩ := step.native
    exact ⟨step.before, step.after, step.fixed, by simp [cost], code, segment, by simpa [cost] using length⟩
  | join _ _ left right =>
    obtain ⟨before, _, first, pos, code, a, count⟩ := left
    obtain ⟨_, after, later, lastPos, rest, b, size⟩ := right
    rw [pos, ← count] at b
    exact ⟨before, after, first.trans later, by rw [cost_append]; omega, _, a.append b,
      by rw [List.length_append, count, size, cost_append]⟩

theorem Run.wrapper (entry : Entry linked initial packet node) (env : Deployment layout ordinary placement linked initial packet start)
    (before : Cursor layout ordinary start m s) (same : SamePermission initial s)
    (path : LogicalLocalPath linked (linkedAddress linked) s sites' t)
    (plan : Timeline layout ordinary) (tick : Nat) :
    ∃ final, Run plan linked initial packet tick m s [.wrapper sites' (wrapperObservations s sites')]
      (tick + sites'.length) final t ∧ Cursor layout ordinary start final t := by
  obtain ⟨final, ran, view, sys, frame⟩ := path.scheduled env.platform before.view before.system same
    before.physical (ticks plan tick sites'.length) (ticks_length _ _ _)
  exact ⟨final, .single ⟨before.view, view, path.fixed, .wrapper path ran,
    _, scheduled_segment entry.back ran, List.length_map _⟩,
    view, before.system.trans sys, before.physical.trans frame⟩

theorem Edge.segment {k : Nat} (entry : Entry linked initial packet node)
    (view : VirtualState layout m s) (edge : Edge layout ordinary linked k s m last (plan tick)) :
    ∃ op, Segment plan (initial.reg 1) tick m [op] last := by
  obtain ⟨site, atSite, pc, call, _, fx⟩ := edge
  have pos : s.pc = linkedAddress linked + BitVec.ofNat 64 site.offset := by
    rw [siteAt_offset atSite]; exact pc
  exact ⟨_, Segment.edge entry.back (siteAt_member atSite) pos view call fx⟩

theorem Edge.safe {k : Nat} (env : Deployment layout ordinary placement linked initial packet start)
    (edge : Edge layout ordinary linked k s m last peer) :
    ∀ a ∈ fetchGranules s.pc 4, CallAccess (scope linked initial packet.size) (memoryEvent a) := by
  obtain ⟨_, _, _, _, grants, _⟩ := edge
  exact fun a h => env.access (grants a h)

end Discv5.PacketDecode.RISCV64
