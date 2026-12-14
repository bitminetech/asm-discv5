import ImportedProofs.Discv5PacketDecode.RISCV64.Complete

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

structure Context (layout : TranslatedMemory) (ordinary : Addr → Prop) (placement : Placement)
    (linked : LinkedImage) (initial : CPU) (packet : ByteList) (node : NodeId) (start : RegisterMachine) : Prop where
  entry : Entry linked initial packet node
  env : Deployment layout ordinary placement linked initial packet start
  load : LoadPlatform layout ordinary linked initial start

/-- An actual sequence of Sail retirements stopping at the link. -/
structure CompletedCall (plan : Timeline layout ordinary) (initial : CPU) (start : RegisterMachine)
    (ops : List instruction) (final : RegisterMachine) : Prop where
  actual : Actual plan (initial.reg 1) 0 start ops final
  returned : final.regs.get? .PC = some (initial.reg 1)

structure FullRun (plan : Timeline layout ordinary) (linked : LinkedImage) (initial : CPU)
    (packet : ByteList) (node : NodeId) (start : RegisterMachine) (ops : List instruction)
    (final : RegisterMachine) (trace : List Observation) (t : CPU) : Prop where
  recording : Run plan linked initial packet 0 start initial trace ops.length final t
  cursor : Cursor layout ordinary start final t
  result : Outcome initial t (reference node packet.bytes)
  segment : Segment plan (initial.reg 1) 0 start ops final
  length : ops.length = cost trace
  kept : Fixed initial t
  expected : trace = script linked (places initial) packet node

theorem full_run (ctx : Context layout ordinary placement linked initial packet node start)
    (plan : Timeline layout ordinary) :
    ∃ ops final trace t, FullRun plan linked initial packet node start ops final trace t := by
  obtain ⟨t, ⟨finish, final, ran, cursor⟩, result⟩ :=
    complete ctx.entry ctx.env ctx.load plan
  obtain ⟨_, _, kept, pos, ops, segment, len⟩ := ran.summary
  rw [pos, Nat.zero_add, ← len] at ran
  exact ⟨_, _, _, _, ran, cursor, result, segment, len, kept, rfl⟩

theorem FullRun.completed (full : FullRun plan linked initial packet node start ops final trace t) :
    CompletedCall plan initial start ops final :=
  ⟨full.segment.steps.native, full.cursor.view.regs.pc.trans (congrArg some full.result.1)⟩

theorem CompletedCall.unique (a : CompletedCall plan initial start ops final)
    (b : CompletedCall plan initial start more last) :
    ops = more ∧ final = last :=
  a.actual.unique a.returned b.actual b.returned

theorem CompletedCall.recovers (ctx : Context layout ordinary placement linked initial packet node start)
    (call : CompletedCall plan initial start ops final) :
    ∃ trace t, FullRun plan linked initial packet node start ops final trace t := by
  obtain ⟨_, _, trace, t, full⟩ := full_run ctx plan
  obtain ⟨rfl, rfl⟩ := call.unique full.completed
  exact ⟨trace, t, full⟩

theorem CompletedCall.longest (done : CompletedCall plan initial start ops final)
    (partialRun : Actual plan (initial.reg 1) 0 start more last) : more.length ≤ ops.length := by
  rcases Nat.le_total more.length ops.length with le | le
  · exact le
  · rw [(done.actual.maximal done.returned partialRun le).1]

end Discv5.PacketDecode.RISCV64
