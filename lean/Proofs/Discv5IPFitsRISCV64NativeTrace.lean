import Models.Discv5IPFitsRISCV64Claims
import Proofs.Discv5IPFitsRISCV64Native
import Proofs.Discv5IPFitsRISCV64ExecutedEvents
import Proofs.Discv5IPFitsRISCV64RestSafety

set_option maxRecDepth 100000
set_option maxHeartbeats 1800000
namespace Discv5.IPFits.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

theorem TracedRun.append {base stop : Address} {s t u : Machine} {a b : List Event}
    (left : TracedRun base stop s a t) (right : TracedRun base stop t b u) :
    TracedRun base stop s (a ++ b) u := by
  induction left with
  | done => exact right
  | next running step observed rest ih => exact .next running step observed (ih right)

theorem TracedRun.native {base stop : Address} {s t : Machine} {trace : List Event}
    (run : TracedRun base stop s trace t) : NativeRun stop s trace.length t := by
  induction run with
  | done => exact .done _
  | next running step observed rest ih => exact .next running step ih

/-- Match any first-return native pre against a traced run. This includes
prefixes ending in the middle of a linked callee. -/
theorem TracedRun.match_prefix {base stop : Address} {s t u : Machine} {trace : List Event} {n : Nat}
    (full : TracedRun base stop s trace t) (candidate : NativeRun stop s n u)
    (finished : t.regs.get? .PC = some stop) :
    ∃ pre suffix, trace = pre ++ suffix ∧ pre.length = n ∧ TracedRun base stop s pre u := by
  induction full generalizing n u with
  | done =>
    cases candidate with
    | done => exact ⟨[], [], rfl, rfl, .done _⟩
    | next running _ _ => exact (running finished).elim
  | @next before after final event tail running step observed rest ih =>
    cases candidate with
    | done => exact ⟨[], event :: tail, rfl, rfl, .done _⟩
    | next _ other following =>
      have same := step.deterministic other
      cases same
      obtain ⟨pre, suffix, eq, size, traced⟩ := ih following finished
      refine ⟨event :: pre, suffix, ?_, ?_, .next running step observed traced⟩
      · simp only [List.cons_append, List.cons.injEq, true_and]; exact eq
      · simp only [List.length_cons]; omega

private theorem lan_traced {p : Placement} {initial s t : Machine} {base stop : Address}
    {trace : List Discv5.IPLAN.RISCV64.Observation} (entry : Entry p initial base)
    (run : Discv5.IPLAN.RISCV64.Replay (lanTarget base) stop s trace t) :
    TracedRun base (returnPC initial) s (trace.map Event.lan) t := by
  induction run with
  | done => exact .done _
  | next site member pc inside fetched decoded retired tail ih =>
    apply TracedRun.next ?_ (.step (convert site.encoding) site.instr ?_ ?_ ?_) ?_ ih
    · intro same
      exact lan_away entry site member (Option.some.inj (pc.symm.trans same))
    · rw [converted_fetch]; exact fetched
    · rw [converted_decode]; exact decoded
    · rw [converted_width, ← lan_retire member]; exact retired
    · exact ⟨site, member, rfl, pc⟩

private theorem prefix_traced {p : Placement} {initial s t : Machine} {base : Address}
    {trace : List Discv5.Model.PrefixEqual.RISCV64.Observation} (entry : Entry p initial base)
    (run : Discv5.Model.PrefixEqual.RISCV64.Replay (prefixTarget base) s trace t) :
    TracedRun base (returnPC initial) s (trace.map Event.prefix) t := by
  induction run with
  | done => exact .done _
  | next site member pc fetched decoded retired tail ih =>
    apply TracedRun.next ?_ (.step (convert site.encoding) site.instr ?_ ?_ ?_) ?_ ih
    · intro same
      exact prefix_away entry site member (Option.some.inj (pc.symm.trans same))
    · rw [converted_fetch]; exact fetched
    · rw [converted_decode]; exact decoded
    · rw [converted_width, ← prefix_retire member]; exact retired
    · exact ⟨site, member, rfl, pc⟩

theorem replay_traced {p : Placement} {initial s t : Machine} {base : Address}
    {trace : List Event} (entry : Entry p initial base) (run : Replay base (returnPC initial) s trace t) :
    TracedRun base (returnPC initial) s trace t := by
  induction run with
  | done => exact .done _
  | next site member pc inside fetched decoded retired tail ih =>
    apply TracedRun.next ?_ (.step site.encoding site.instr fetched decoded ?_) ?_ ih
    · intro same
      exact inside (Option.some.inj (pc.symm.trans same))
    · rw [← caller_retire member]; exact retired
    · exact ⟨site, member, rfl, pc⟩
  | @lan child middle final childTrace tail atPC inside call resume rest ih =>
    have childPC : Discv5.IPLAN.RISCV64.pc child = lanTarget base := by
      unfold Discv5.IPLAN.RISCV64.pc
      rw [atPC]
      rfl
    have childRun := call.1
    rw [childPC] at childRun
    exact (lan_traced entry childRun).append ih
  | @prefixCall child middle final childTrace tail atPC inside call resume rest ih =>
    have childPC : Discv5.Model.PrefixEqual.RISCV64.pc child = prefixTarget base := by
      unfold Discv5.Model.PrefixEqual.RISCV64.pc
      rw [atPC]
      rfl
    have childRun := call.1
    rw [childPC] at childRun
    exact (prefix_traced entry childRun).append ih

theorem native_prefix_events_granted {p : Placement} {s u : Machine} {base : Address} {n : Nat}
    (entry : Entry p s base) (steps : NativeRun (returnPC s) s n u) :
    ∃ trace, trace.length = n ∧ TracedRun base (returnPC s) s trace u ∧
      ∀ event ∈ trace, EventGranted p s event := by
  obtain ⟨t, full, run, safe, frame, returned, value, sp, saved⟩ := function_run_granted entry
  have traced := replay_traced entry run
  obtain ⟨seen, suffix, eq, size, pre⟩ := traced.match_prefix steps returned
  refine ⟨seen, size, pre, ?_⟩
  intro event belongs
  apply safe event
  rw [eq]
  exact List.mem_append_left _ belongs

theorem native_prefix_complete_grants {p : Placement} {s u : Machine} {base : Address} {n : Nat}
    (entry : Entry p s base) (steps : NativeRun (returnPC s) s n u) :
    ∃ trace, trace.length = n ∧ TracedRun base (returnPC s) s trace u ∧
      ∀ event ∈ trace, EventGranted p s event ∧ FetchGranted p base event ∧ ExecutedEvent base event := by
  obtain ⟨t, full, run, safe, frame, returned, value, sp, saved⟩ := function_run_granted entry
  obtain ⟨seen, suffix, eq, size, pre⟩ := (replay_traced entry run).match_prefix steps returned
  refine ⟨seen, size, pre, ?_⟩
  intro event belongs
  have inFull : event ∈ full := by rw [eq]; exact List.mem_append_left _ belongs
  exact ⟨safe event inFull, replay_fetch_granted entry run event inFull, replay_executed_events run event inFull⟩

end Discv5.IPFits.RISCV64
