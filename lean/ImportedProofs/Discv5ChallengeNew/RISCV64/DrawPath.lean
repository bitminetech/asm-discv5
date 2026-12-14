import ImportedProofs.Discv5ChallengeNew.RISCV64.RandomPrefix
import ImportedProofs.Discv5ChallengeNew.RISCV64.CopyRun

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

open Discv5.Random.RISCV64 (ScheduledSegment)
open Discv5.Reseed.RISCV64 (applyPeer)

theorem draw_prefix {n : RegisterMachine} {ws}
    (away : ¬ InLoans (codeLoans linked) (s.reg 1))
    (copyAway : ∀ site ∈ Discv5.Copy.RISCV64.sites,
      fieldBase linked + BitVec.ofNat 64 site.offset ≠ s.reg 1)
    (segment : ScheduledSegment layout ordinary linked m ws n) :
    ∃ code, NativePrefix layout ordinary (s.reg 1) m ws code n := by
  induction segment with
  | wrapper path => exact random_local_prefix path (random_path_away away)
  | single member pc run =>
    cases run with
    | cons retired _ tail =>
      cases tail
      exact ⟨_, .retire (fun h => random_path_away away _ member (Option.some.inj (pc.symm.trans h)))
        retired (.done _)⟩
  | sha path => exact ⟨_, random_sha_prefix path (random_sha_path_away away)⟩
  | copy profile path =>
    rw [random_copy_address] at path
    exact copy_schedule_is_prefix path profile (fun _ _ => rfl) copyAway
  | append _ _ left right =>
    obtain ⟨_, head⟩ := left
    obtain ⟨_, tail⟩ := right
    exact ⟨_, head.append tail⟩

theorem unrestricted_prefix {owns : Addr → Prop} {n : RegisterMachine} {stop : Addr}
    {ws : List (Option (PeerWrite layout ordinary))} {code}
    (run : NativePrefix (restrictOwnership layout owns) ordinary stop m
      (ws.map (Option.map (restrictPeer (owns := owns)))) code n) :
    NativePrefix layout ordinary stop m ws code n := by
  induction ws generalizing m code with
  | nil =>
    rw [List.map_nil] at run
    cases run
    exact .done _
  | cons w ws ih =>
    rw [List.map_cons] at run
    cases run with
    | retire live step rest =>
      rw [restrictedPeer_same] at step
      exact .retire live step (ih rest)

theorem draw_execution {owns : Addr → Prop} {n : RegisterMachine}
    (entry : Entry layout ordinary p linked s initial) (plan : Timeline layout ordinary)
    (start cost : Nat)
    (writes : Footprint m (ticks plan start cost) n)
    (segment : ScheduledSegment (restrictOwnership layout owns) ordinary linked m
      ((ticks plan start cost).map (Option.map (restrictPeer (owns := owns)))) n) :
    ∃ code, ExecutionAt plan (s.reg 1) start m code n ∧ code.length = cost := by
  obtain ⟨code, native⟩ := draw_prefix entry.returnOutside (copy_continues entry) segment
  have run := unrestricted_prefix native
  have bound := run.lengths.trans (ticks_length plan start cost)
  exact ⟨_, by unfold ExecutionAt; rw [bound]; exact ⟨run, writes⟩, bound⟩

end Discv5.ChallengeNew.RISCV64
