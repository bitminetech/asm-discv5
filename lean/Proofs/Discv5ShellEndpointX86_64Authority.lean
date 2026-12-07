import Proofs.Discv5ShellEndpointX86_64Scope

namespace Discv5.ShellEndpoint.X86_64

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.Bucket.X86_64 (offset_in)
open Discv5.ShellSockaddr.X86_64 (shift_span sitePC)

set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

private theorem fetch_grant {profile : Profile} {g : Grants} {s : Cpu}
    (entry : Entry profile g s) (off width : Nat) (fit : off+width ≤ (image profile).length) :
    ∀ k < width, let a := sitePC s.rip off + BitVec.ofNat 64 k
      (code profile s).Contains a ∧ g.executable a ∧ canonical a = true := by
  intro k inside
  have owned := shift_span entry.codeValid fit k inside
  exact ⟨owned, entry.codeGrant _ owned⟩

private theorem grant_plain {profile : Profile} {g : Grants} {s : Cpu}
    (entry : Entry profile g s) (off width : Nat) (fetch : off+width ≤ (image profile).length) :
    EventGranted profile g s (plain s off width) := by
  refine ⟨fetch_grant entry off width fetch, ?_, ?_⟩
  all_goals intro a w impossible; contradiction

private theorem grant_reading {profile : Profile} {g : Grants} {s : Cpu}
    (entry : Entry profile g s) (off width loc size : Nat)
    (fetch : off+width ≤ (image profile).length) (fit : loc+size ≤ 24) :
    EventGranted profile g s (reading s off width loc size) := by
  refine ⟨fetch_grant entry off width fetch, ?_, ?_⟩
  · intro a w h
    have same := Option.some.inj h
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    intro k inside
    let byte := input s + BitVec.ofNat 64 loc + BitVec.ofNat 64 k
    have owned : (inputRegion s).Contains byte ∨ (returnSlot s).Contains byte :=
      .inl (shift_span entry.inputValid fit k inside)
    exact ⟨owned, entry.readGrant _ owned⟩
  · intro a w impossible
    contradiction

private theorem grant_writing {profile : Profile} {g : Grants} {s : Cpu}
    (entry : Entry profile g s) (off width loc size : Nat)
    (fetch : off+width ≤ (image profile).length) (fit : loc+size ≤ 32) :
    EventGranted profile g s (writing s off width loc size) := by
  refine ⟨fetch_grant entry off width fetch, ?_, ?_⟩
  · intro a w impossible
    contradiction
  · intro a w h
    have same := Option.some.inj h
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    intro k inside
    have owned := shift_span entry.outputValid fit k inside
    exact ⟨owned, entry.writeGrant _ owned⟩

private theorem grant_ret {profile : Profile} {g : Grants} {s : Cpu}
    (entry : Entry profile g s) (off : Nat) (fetch : off+1 ≤ (image profile).length) :
    EventGranted profile g s (returning s off) := by
  refine ⟨fetch_grant entry off 1 fetch, ?_, ?_⟩
  · intro a w h
    have same := Option.some.inj h
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl⟩ := same
    intro k inside
    let byte := s.regs.rsp + BitVec.ofNat 64 k
    have owned : (inputRegion s).Contains byte ∨ (returnSlot s).Contains byte :=
      .inr (offset_in entry.stackValid inside)
    exact ⟨owned, entry.readGrant _ owned⟩
  · intro a w impossible
    contradiction

theorem grant_trace {profile : Profile} {g : Grants} {s : Cpu} (entry : Entry profile g s)
    (event : Access) (member : event ∈ nativeTrace profile s) : EventGranted profile g s event := by
  cases profile
  all_goals unfold nativeTrace suffix at member
  all_goals (repeat' first | split at member)
  all_goals simp only [prepareTrace, familyTrace, trace4, trace6, reduceCtorEq, if_pos, if_false,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
  all_goals repeat' first | rcases member with member | member
  all_goals first
    | apply grant_plain entry <;> decide
    | apply grant_reading entry <;> decide
    | apply grant_writing entry <;> decide
    | apply grant_ret entry <;> decide

theorem prove (profile : Profile) : Equal (requirements profile) where
  reference := fun _ _ _ _ entry executed => reference_match (complete entry executed)
  abi := fun _ _ _ _ entry executed => (complete entry executed).abi
  memorySafety := by
    intro g s t trace entry done
    have facts := complete entry done
    exact ⟨fun e h => grant_trace entry e (facts.observations ▸ h), facts.frame⟩
  termination := by
    intro g s entry
    obtain ⟨t, trace, facts⟩ := native_run entry
    exact ⟨t, trace, facts.completed, facts.observations.symm ▸ trace_bound profile s,
      fun _ _ other => other.unique facts.completed⟩
  concurrency := by
    intro g s u t trace left right pub _ done
    have facts := complete left done
    obtain ⟨v, other, run⟩ := native_run right
    have eq := (facts.observations.trans (trace_public pub)).trans run.observations.symm
    exact ⟨v, eq.symm ▸ run.completed, reference_match run⟩
  publicTrace := by
    intro g s u t v trace other left right pub done ran
    exact ((complete left done).observations.trans (trace_public pub)).trans (complete right ran).observations.symm
  disclosure := by
    intro g s u t v trace other left right pub done ran
    have a := complete left done
    have b := complete right ran
    exact ⟨(a.observations.trans (trace_public pub)).trans b.observations.symm,
      (a.status.trans (status_public pub)).trans b.status.symm, a.frame, b.frame,
      fun bytes => (scope_independent left right pub.source bytes done ran).2⟩
  timing := by
    intro cost g s u t v trace other left right pub done ran
    have eq := ((complete left done).observations.trans (trace_public pub)).trans (complete right ran).observations.symm
    rw [eq]
  effects := fun _ _ _ _ entry executed => (complete entry executed).effects

end Discv5.ShellEndpoint.X86_64
