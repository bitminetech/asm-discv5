import Proofs.Discv5SetEndpointRISCV64CountedAll

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

/-- A one-to-one association between reported access events and actual Sail
retirements, including events inside linked child calls. -/
inductive ObservedRetires {α : Type} : Machine → List α → Machine → Prop where
  | done (s : Machine) : ObservedRetires s [] s
  | next {s t u : Machine} {event : α} {tail : List α}
      (step : NativeStep s t) (rest : ObservedRetires t tail u) :
      ObservedRetires s (event :: tail) u

theorem ObservedRetires.append {α : Type} {s t u : Machine} {left right : List α}
    (first : ObservedRetires s left t) (second : ObservedRetires t right u) :
    ObservedRetires s (left ++ right) u := by
  induction first with
  | done => exact second
  | next step rest ih => exact .next step (ih second)

theorem ObservedRetires.mapEvents {α β : Type} {s t : Machine} {trace : List α}
    (run : ObservedRetires s trace t) (f : α → β) : ObservedRetires s (trace.map f) t := by
  induction run with
  | done => exact .done _
  | next step rest ih => exact .next step ih

theorem copy_observed {base : Address} {s t : Machine} {trace : List Discv5.Copy.RISCV64.Access}
    (run : Discv5.Copy.RISCV64.Retires base s trace t) : ObservedRetires s trace t := by
  induction run with
  | done => exact .done _
  | @next before after final tail site member pc fetched decoded retired kept rest ih =>
    have native := copy_native (Discv5.Copy.RISCV64.Retires.next site member pc fetched decoded retired kept (.done _))
    cases native with
    | next step finish =>
      cases finish
      exact .next step ih

theorem store_observed {base : Address} {s t : Machine} {trace : List Discv5.StoreBE.RISCV64.Access}
    (run : Discv5.StoreBE.RISCV64.Retires base s trace t) : ObservedRetires s trace t := by
  induction run with
  | done => exact .done _
  | @next before after final tail site member pc fetched decoded retired kept rest ih =>
    have native := store_native (Discv5.StoreBE.RISCV64.Retires.next site member pc fetched decoded retired kept (.done _))
    cases native with
    | next step finish =>
      cases finish
      exact .next step ih

theorem entry_observed {base stop : Address} {s t : Machine} {trace : List Discv5.EntrySet.RISCV64.Access}
    (run : Discv5.EntrySet.RISCV64.Replay base stop s trace t) : ObservedRetires s trace t := by
  induction run with
  | done => exact .done _
  | next i pc inside fetched decoded retired rest ih =>
    have native := entry_native (Discv5.EntrySet.RISCV64.Replay.next i pc inside fetched decoded retired (.done _))
    cases native with
    | next step finish =>
      cases finish
      exact .next step ih
  | copy offset linked pc inside callerLink executed returned rest ih =>
    exact (copy_observed executed.retires |>.mapEvents Discv5.EntrySet.RISCV64.copyAccess).append ih

theorem Replay.observed {p : Placement} {base stop : Address} {s t : Machine} {trace : List Event}
    (run : Replay p base stop s trace t) : ObservedRetires s trace t := by
  induction run with
  | done => exact .done _
  | next i pc inside fetched decoded retired rest ih => exact .next (.step _ _ fetched decoded retired) ih
  | entrySet offset call pc inside callerLink ready executed returned rest ih =>
    exact (entry_observed executed.1 |>.mapEvents Event.entrySet).append ih
  | storeBE pc inside callerLink ready executed returned rest ih =>
    exact (store_observed executed.retires |>.mapEvents Event.storeBE).append ih

/-- Locate the next observed access at an arbitrary actual native prefix. -/
theorem ObservedRetires.locate {α : Type} {s t u : Machine} {trace : List α} {stop : Address} {n : Nat}
    (run : ObservedRetires s trace t) (part : NativeRun stop s n u) (short : n < trace.length) :
    ∃ before event after v, trace = before ++ event :: after ∧ before.length = n ∧
      NativeStep u v ∧ ObservedRetires v after t := by
  induction run generalizing n u with
  | done => simp at short
  | @next before middle final event tail step rest ih =>
    cases part with
    | done => exact ⟨[],event,tail,middle,rfl,rfl,step,rest⟩
    | next away step' following =>
      have same := step.deterministic step'
      cases same
      obtain ⟨earlier,nextEvent,after,v,eq,count,nextStep,remaining⟩ := ih following (by simp only [List.length_cons] at short; omega)
      exact ⟨event :: earlier,nextEvent,after,v,by simp [eq],by simp [count],nextStep,remaining⟩

/-- Every actual pre-return retirement has an associated granted observation,
including retirements in both levels of linked helpers. -/
theorem actual_retirement_granted {p : Placement} {s t u : Machine} {base : Address}
    {trace : List Event} {n : Nat} (entry : Entry p s base) (done : Completed p base s t trace)
    (part : NativeRun (link s) s n u) (short : n < trace.length) :
    ∃ before event after v, trace = before ++ event :: after ∧ before.length = n ∧
      NativeStep u v ∧ EventGranted p s base event := by
  obtain ⟨before,event,after,v,eq,count,step,remaining⟩ := done.1.observed.locate part short
  have grants := (completed_count_and_grants entry done).2
  have member : event ∈ trace := by rw [eq]; simp
  exact ⟨before,event,after,v,eq,count,step,grants event member⟩

theorem actual_retirement_no_peer_conflict {p : Placement} {s t u : Machine} {base peer : Address}
    {trace : List Event} {n : Nat} (entry : Entry p s base) (done : Completed p base s t trace)
    (part : NativeRun (link s) s n u) (short : n < trace.length)
    (away : ∀ a, Protected s base a → p.physical a ≠ peer) :
    ∃ before event after v, trace = before ++ event :: after ∧ before.length = n ∧
      NativeStep u v ∧ ∀ a, EventFootprint event a → p.physical a ≠ peer := by
  obtain ⟨before,event,after,v,eq,count,step,granted⟩ := actual_retirement_granted entry done part short
  exact ⟨before,event,after,v,eq,count,step,fun a foot => away a (granted_footprint_protected granted foot)⟩

end Discv5.SetEndpoint.RISCV64
