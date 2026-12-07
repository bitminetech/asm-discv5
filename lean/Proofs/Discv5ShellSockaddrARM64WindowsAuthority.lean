import Proofs.Discv5ShellSockaddrARM64WindowsContract

namespace Discv5.ShellSockaddr.ARM64.Windows

open Arm64 Discv5.Baseline
open Linux (nativeTrace v4Trace v6Trace rejectedTrace trace_bound trace_public status_public)

theorem fetch_grant {s : State} (entry : Entry .windows s) (site : Fin 37) :
    Span s.pc 148 (sitePC s.pc site.val) 4 ∧ s.mem.canExec (sitePC s.pc site.val) 4 = true :=
  ⟨slice (off := 4 * site.val) (by have h := site.isLt; omega), (entry.image site).2.1⟩

theorem grant_plain {s : State} (entry : Entry .windows s) (site : Fin 37) :
    EventGranted .windows s (plain s site.val) := by
  obtain ⟨fetch, exec⟩ := fetch_grant entry site
  refine ⟨fetch, exec, ?_, ?_⟩ <;> intro a w impossible <;> contradiction

theorem grant_reading {s : State} (entry : Entry .windows s) (site : Fin 37)
    (off width : Nat) (fit : off + width ≤ 32) : EventGranted .windows s (reading s site.val off width) := by
  obtain ⟨fetch, exec⟩ := fetch_grant entry site
  refine ⟨fetch, exec, ?_, ?_⟩
  · intro a w h
    have same := Option.some.inj h
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    exact ⟨slice fit, (read_slice entry (Discv5.ENREndpoint.ARM64.Frame.refl _ _) off width fit).1⟩
  · intro a w impossible
    contradiction

theorem grant_writing {s : State} (entry : Entry .windows s) (site : Fin 37)
    (off width : Nat) (fit : off + width ≤ 32) : EventGranted .windows s (writing s site.val off width) := by
  obtain ⟨fetch, exec⟩ := fetch_grant entry site
  refine ⟨fetch, exec, ?_, ?_⟩
  · intro a w impossible
    contradiction
  intro a w h
  have same := Option.some.inj h
  simp only [Prod.mk.injEq] at same
  obtain ⟨rfl, rfl⟩ := same
  exact ⟨slice fit, write_slice entry (Discv5.ENREndpoint.ARM64.Frame.refl _ _) off width fit⟩

private theorem grant_plain_at {s : State} (entry : Entry .windows s) (site : Nat) (bound : site < 37) :
    EventGranted .windows s (plain s site) := grant_plain entry ⟨site, bound⟩

private theorem grant_reading_at {s : State} (entry : Entry .windows s) (site off width : Nat)
    (bound : site < 37) (fit : off + width ≤ 32) :
    EventGranted .windows s (reading s site off width) := grant_reading entry ⟨site, bound⟩ off width fit

private theorem grant_writing_at {s : State} (entry : Entry .windows s) (site off width : Nat)
    (bound : site < 37) (fit : off + width ≤ 32) :
    EventGranted .windows s (writing s site off width) := grant_writing entry ⟨site, bound⟩ off width fit

theorem grant_trace {s : State} (entry : Entry .windows s) (event : Observation)
    (member : event ∈ nativeTrace s) : EventGranted .windows s event := by
  unfold nativeTrace at member
  split at member <;> try split at member
  all_goals first
    | unfold v4Trace prepareTrace at member
    | unfold v6Trace at member
      split at member <;> unfold prepareTrace at member
    | unfold rejectedTrace at member
      split at member <;> unfold prepareTrace at member
  all_goals simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals
    repeat' first | rcases member with member | member
  all_goals
    first
    | apply grant_plain_at entry <;> decide
    | apply grant_reading_at entry <;> decide
    | apply grant_writing_at entry <;> decide

theorem prove : Equal Discv5.ShellSockaddr.ARM64.Windows.requirements where
  reference := fun _ _ _ _ entry encoded executed => reference (complete entry executed) encoded
  abi := fun _ _ _ entry executed => (complete entry executed).abi
  memorySafety := by
    intro s t trace entry done
    have facts := complete entry done
    exact ⟨fun e h => grant_trace entry e (facts.traceEq ▸ h), facts.frame⟩
  termination := by
    intro s entry
    obtain ⟨t, trace, facts⟩ := execute entry
    exact ⟨t, trace, facts.completed, facts.traceEq.symm ▸ trace_bound s,
      fun _ _ other => other.unique facts.completed⟩
  concurrency := by
    intro s u t trace e left right pub _ encoded done
    have facts := complete left done
    obtain ⟨v, other, run⟩ := execute right
    have eq := (facts.traceEq.trans (trace_public pub)).trans run.traceEq.symm
    exact ⟨v, eq.symm ▸ run.completed, reference run encoded⟩
  publicTrace := by
    intro s u t v trace other left right pub done ran
    exact ((complete left done).traceEq.trans (trace_public pub)).trans (complete right ran).traceEq.symm
  disclosure := by
    intro s u t v trace other left right pub done ran
    have a := complete left done
    have b := complete right ran
    exact ⟨(a.traceEq.trans (trace_public pub)).trans b.traceEq.symm,
      (a.status.trans (status_public pub)).trans b.status.symm, a.frame, b.frame⟩
  timing := by
    intro cost s u t v trace other left right pub done ran
    have eq := ((complete left done).traceEq.trans (trace_public pub)).trans (complete right ran).traceEq.symm
    rw [eq]
  effects := fun _ _ _ entry executed => (complete entry executed).effects

end Discv5.ShellSockaddr.ARM64.Windows
