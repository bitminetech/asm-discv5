import Proofs.Discv5NodeAddRISCV64InstallPrelude

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.RISCV64.LinkedFetch (offset_in_region)
open Discv5.SetEndpoint.RISCV64 (aligned_add mapped_bytes_congr)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem refreshed_timer {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s t)
    (sp : t.regs.get? .x2 = some (localStack s).base)
    (pc : t.regs.get? .PC = some (base + 228#64)) (ctx : t.regs.get? .x26 = some (scratchBase s))
    (clock : t.regs.get? .x5 = some (now p s))
    (old : mappedBytes (view p t) (stateBase p s + 168#64) 8 = nextRefresh p s) :
    ∃ u trace, Replay base (continuation s) t trace u ∧ trace.length ≤ 5 ∧ Frame p s u ∧
      u.regs.get? .PC = some (base + 248#64) ∧
      (∀ r, r = .x2 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 → u.regs.get? r = t.regs.get? r) ∧
      WritesWithin p t u (refreshLoan p s).base 8 ∧
      mappedBytes (view p u) (stateBase p s + 168#64) 8 = refreshTime (tableView p s) ∧
      (SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧
      trace = refreshTimerTrace base (scratchBase s) (stateBase p s) (nextRefresh p s) := by
  obtain ⟨⟨_,⟨run,peer⟩,runLen,runExact⟩,post,loc,kept⟩ := refresh_timer entry frame sp pc ctx clock
  let previous := mappedBytes (view p t) (stateBase p s + 168#64) 8
  let a := registerStep base (⟨84,by decide⟩ : SiteIndex) t (.Regidx 6) (stateBase p s)
  let b := registerStep base (⟨85,by decide⟩ : SiteIndex) a (.Regidx 7) previous
  let c := branchState b (if previous = 0#64 then base + 240#64 else base + 248#64)
  let d := registerStep base (⟨87,by decide⟩ : SiteIndex) c (.Regidx 5) (now p s+1000#64)
  let u := if previous = 0#64 then storedWord p base (⟨88,by decide⟩ : SiteIndex) d
    (stateBase p s + 168#64) (now p s+1000#64) else c
  have cMem : c.mem = t.mem :=
    (register_memory _ _ _ _ _).trans (register_memory _ _ _ _ _)
  refine ⟨u,_,run.replay,runLen,post,loc,kept,?_,?_,⟨run,peer⟩,runExact.trans (congrArg (refreshTimerTrace base (scratchBase s) (stateBase p s)) old)⟩
  all_goals
    have valid := (refresh_region entry).1
    have owns : SpanOf (Writable p s) (refreshLoan p s).base 8 := by
      intro j hj
      exact ⟨refreshLoan p s,by simp [writeRegions],offset_in_region valid hj⟩
    have aligned : (refreshLoan p s).base.toNat % 8 = 0 :=
      aligned_add (by decide) entry.stateAligned (by decide)
    obtain effect : BytePatch p d (storedWord p base (⟨88,by decide⟩ : SiteIndex) d
        (stateBase p s + 168#64) (now p s+1000#64)) (refreshLoan p s).base 8
        (fun j => ((now p s+1000#64) >>> (8*j)).setWidth 8) :=
      stored_word_effect entry _ _ owns aligned
    by_cases zero : previous = 0#64
  · rw [show u = _ from if_pos zero]
    intro a denied
    exact (effect.1 a denied).trans (congrArg (fun m => m[a]?) ((register_memory _ _ _ _ _).trans cMem))
  · rw [show u = c from if_neg zero]
    exact fun a _ => congrArg (fun m => m[a]?) cMem
  · rw [show u = _ from if_pos zero]
    have noTimer : nextRefresh p s = 0 := old.symm.trans zero
    exact effect.word.trans (by simp [refreshTime,tableView,noTimer])
  · rw [show u = c from if_neg zero]
    have map : view p c = view p t := by unfold view; rw [cMem]
    rw [map,old]
    have hasTimer : nextRefresh p s ≠ 0#64 := fun h => zero (old.trans h)
    change nextRefresh p s = if nextRefresh p s = 0#64 then now p s + 1000#64 else nextRefresh p s
    exact (if_neg hasTimer).symm

theorem WritesWithin.refreshKeepsByte {p : Placement} {s t u : Machine} {base a : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    (writes : WritesWithin p t u (refreshLoan p s).base 8)
    (loan : (stack s).Contains a ∨ (tableLoan p s).Contains a) :
    (view p u).byteAt a = (view p t).byteAt a := by
  obtain ⟨valid,tableApart,stackApart⟩ := refresh_region entry
  have read : Writable p s a := by
    rcases loan with h | h
    · exact ⟨stack s,by simp [writeRegions],h⟩
    · exact ⟨tableLoan p s,by simp [writeRegions],h⟩
  exact writes.preserveByte entry
    (fun j hj => ⟨refreshLoan p s,by simp [writeRegions],offset_in_region valid hj⟩) (.inr read)
    (fun j hj equal => by
      have inside : (refreshLoan p s).Contains a := equal ▸ offset_in_region valid hj
      rcases loan with h | h
      · exact stackApart _ inside h
      · exact tableApart _ inside h)

end Discv5.NodeAdd.RISCV64
