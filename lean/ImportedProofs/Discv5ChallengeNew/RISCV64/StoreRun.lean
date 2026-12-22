import ImportedProofs.Discv5ChallengeNew.RISCV64.StoreResult

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Baseline (Region)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeFind.RISCV64
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerWrite Populated present_of_view)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement} {linked : LinkedImage}
  {s current : CPU} {initial m : RegisterMachine}
open Discv5.Reseed.RISCV64 (SamePermission KeepsEager NativeEffects)
open Discv5.LogDistance.RISCV64 (Site)

open Discv5.StoreBE.RISCV64 (codeRegion CodeLoaded LinuxBoundary virtualMemory)
local notation "StoreMap" => Discv5.StoreBE.RISCV64.Placement
variable {store : StoreMap}

open Discv5.Reseed.RISCV64 (applyHistory applyHistory_view applyHistory_system applyHistory_frame)

structure StoreRun (plan : Timeline layout ordinary) (start : Nat) (store : StoreMap)
    (linked : LinkedImage) (s : CPU) (initial m : RegisterMachine) (current : CPU)
    (last out : RegisterMachine) (events : List Discv5.StoreBE.RISCV64.Access)
    (code : List instruction) : Prop where
  grant : StoreGrant layout store (sequenceBase linked) m
  call : Discv5.StoreBE.RISCV64.Call (sequenceBase linked) m last events
  scheduled : ScheduledStore layout ordinary (sequenceBase linked) m (ticks plan start events.length) events out
  peers : out = applyHistory (ticks plan start events.length).reverse last
  execution : ExecutionAt plan (s.reg 1) start m code out
  length : code.length = events.length
  cost : events.length = 51
  state : CallerState layout ordinary linked s initial out (afterLookup layout last current)
  post : StoreResult linked s current (afterLookup layout last current)
  effects : NativeEffects m out

theorem store_run (entry : Entry layout ordinary p linked s initial)
    (platform : StorePlatform layout ordinary linked s initial store) (image : StoreImage linked s)
    (before : CallerState layout ordinary linked s initial m current)
    (args : SequenceArgs linked s current (s.reg 11 + 127#64))
    (plan : Timeline layout ordinary) (start : Nat) :
    ∃ last out events code, StoreRun plan start store linked s initial m current last out events code := by
  obtain ⟨grant, permit⟩ := store_admission entry platform image before args
  obtain ⟨last, events, call, cost⟩ := (_root_.RISCV64.discv5_store_be.equal.termination _ _ _ grant.entry).1
  have scheduled := store_scheduled grant.entry call permit _ (ticks_length plan start events.length)
  obtain ⟨code, path⟩ := store_schedule_is_prefix scheduled entry.authority.native before.system
    (store_continues entry)
  have length := path.lengths.trans (ticks_length plan start events.length)
  have projection := store_projected grant before.native call
  obtain ⟨post, system, ram⟩ := store_result entry platform before args grant call
  have kept := (_root_.RISCV64.discv5_store_be.equal.abi _ _ _ _ _ grant.entry call).1
  have effects : NativeEffects m last := ⟨kept.effects, kept.tags, kept.choice, kept.counter⟩
  rw [store_output before.native args] at cost
  refine ⟨_, _, _, _, grant, call, scheduled, rfl, ?_, length, cost,
    ⟨applyHistory_view _ projection, post.resources, (before.system.trans system).trans (applyHistory_system _ _),
      (before.physical.trans ram).trans (applyHistory_frame _ _)⟩, post, effects.trans (history_effects _ _)⟩
  unfold ExecutionAt
  rw [length]
  refine ⟨path, history_footprint ⟨?_,ram.present⟩ _⟩
  intro a outside
  have safety := (_root_.RISCV64.discv5_store_be.equal.memorySafety _ _ _ _ _ grant.entry call).2.2.1
  apply safety
  rintro ⟨i, bound, same⟩
  have mapped := BitVec.eq_of_toNat_eq (same.trans (congrArg BitVec.toNat (platform.mapping _)))
  have hit := Discv5.Model.ByteEqual.RISCV64.region_contains_offset _ grant.entry.outputFit i bound
  have dst : (slot s).Contains (Discv5.StoreBE.RISCV64.pointer m + BitVec.ofNat 64 i) := by
    apply (sequence_region entry.slotFits).2
    rw [← store_output before.native args]
    exact hit
  exact outside (mapped.symm ▸ entry.owned _ ⟨slot s, by simp [writeLoans], dst⟩)

end Discv5.ChallengeNew.RISCV64
