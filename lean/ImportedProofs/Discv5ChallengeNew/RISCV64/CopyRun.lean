import ImportedProofs.Discv5ChallengeNew.RISCV64.CopyResult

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

open Discv5.Copy.RISCV64 (codeRegion CodeLoaded LinuxBoundary virtualMemory)
local notation "CopyMap" => Discv5.Copy.RISCV64.Placement
variable {copy : CopyMap}

open Discv5.Reseed.RISCV64 (ScheduledCopyPath applyHistory)
variable {field : Field}

def Field.cost (field : Field) := 7 * field.width + 2

def Field.events (field : Field) (linked : LinkedImage) (s : CPU) :=
  Discv5.Copy.RISCV64.publicTrace (fieldBase linked) field.width
    (field.target s).base (field.source linked s).base

structure CopyRun (plan : Timeline layout ordinary) (start : Nat) (copy : CopyMap)
    (linked : LinkedImage) (s : CPU) (initial m : RegisterMachine) (current : CPU) (field : Field)
    (last out : RegisterMachine) (code : List instruction) : Prop where
  inputView : VirtualState layout m current
  grant : CopyGrant layout copy (fieldBase linked) m
  args : CopyArgs linked s current field
  call : Discv5.Copy.RISCV64.Call (fieldBase linked) m last (field.events linked s)
  scheduled : ScheduledCopyPath layout ordinary (fieldBase linked) m (ticks plan start field.cost)
    (field.events linked s) out
  peers : out = applyHistory (ticks plan start field.cost).reverse last
  execution : ExecutionAt plan (s.reg 1) start m code out
  length : code.length = field.cost
  state : CallerState layout ordinary linked s initial out (copyResult layout current last)
  post : FieldResult linked s current (copyResult layout current last) field
  effects : NativeEffects m out

theorem copy_run (entry : Entry layout ordinary p linked s initial)
    (platform : CopyPlatform layout ordinary linked s initial copy) (image : CopyImage linked s)
    (before : CallerState layout ordinary linked s initial m current)
    (locals : Locals s current) (args : CopyArgs linked s current field)
    (plan : Timeline layout ordinary) (start : Nat) :
    ∃ last out code, CopyRun plan start copy linked s initial m current field last out code := by
  obtain ⟨grant, permit⟩ := copy_admission entry platform image before args
  have slots : (ticks plan start field.cost).length = 7 * (current.reg 12).toNat + 2 := by
    rw [args.size, ticks_length]
    rfl
  obtain ⟨last, out, events, call, scheduled, projection, effect, kept, _, system, frame, history, trace⟩ :=
    copy_scheduled grant before.native permit entry.authority.ownsOrdinary _ slots
  obtain ⟨dst, src, size, _⟩ := Discv5.Random.RISCV64.native_copy_registers before.native
  rw [dst, src, size, args.size, args.dst, args.src] at trace
  subst events
  obtain ⟨code, path⟩ := copy_schedule_is_prefix scheduled entry.authority.native before.system
    (copy_continues entry)
  have length := path.lengths.trans (ticks_length plan start field.cost)
  have post := field_result entry before locals args effect kept
  have effects : NativeEffects m last := ⟨kept.effects, kept.tags, kept.choice, kept.counter⟩
  refine ⟨_, _, _, before.native, grant, args, call, scheduled, history, ?_, length,
    ⟨projection, post.resources, before.system.trans system, before.physical.trans frame⟩, post, ?_⟩
  · unfold ExecutionAt
    rw [length]
    refine ⟨path, ?_⟩
    rw [history]
    apply history_footprint
    have safety := (_root_.RISCV64.discv5_copy.equal.memorySafety _ _ _ _ _ grant.entry call).2.2.2
    refine ⟨?_,safety.2.present⟩
    intro a outside
    exact safety.1 a.toNat (fun hit => outside (grant.owned a hit))
  · rw [history]
    exact effects.trans (history_effects _ _)

end Discv5.ChallengeNew.RISCV64
