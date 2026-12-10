import Proofs.Discv5SetEndpointRISCV64NativeObserved

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

theorem NativeObservation.step {base : Address} {s t : Machine} {e : Event}
    (observed : NativeObservation base s e t) : NativeStep s t := by
  cases observed with
  | caller i pc fetched decoded retired => exact .step _ _ fetched decoded retired
  | entrySet i pc fetched decoded retired =>
    have same : retireDecoded (Discv5.EntrySet.RISCV64.siteAt i).encoding.width
        (Discv5.EntrySet.RISCV64.siteAt i).instr =
        Discv5.EntrySet.RISCV64.retireDecoded (Discv5.EntrySet.RISCV64.siteAt i).encoding.width
          (Discv5.EntrySet.RISCV64.siteAt i).instr := by
      simp only [retireDecoded,Discv5.EntrySet.RISCV64.retireDecoded,
        entry_execute (Discv5.EntrySet.RISCV64.listed i)]
      rfl
    exact .step _ _ fetched decoded (same ▸ retired)
  | copy next =>
    have run := copy_native next
    cases run with
    | next step tail => cases tail; exact step
  | storeBE next =>
    have run := store_native next
    cases run with
    | next step tail => cases tail; exact step

theorem ObservedNativeRun.append {base stop : Address} {s t u : Machine} {a b : List Event}
    (left : ObservedNativeRun base stop s a t) (right : ObservedNativeRun base stop t b u) :
    ObservedNativeRun base stop s (a ++ b) u := by
  induction left with
  | done => exact right
  | next inside step tail ih => exact .next inside step (ih right)

theorem copy_exact_observations {p : Placement} {initial s t : Machine} {base : Address}
    {trace : List Discv5.Copy.RISCV64.Access} (entry : Entry p initial base)
    (run : Discv5.Copy.RISCV64.Retires (Discv5.EntrySet.RISCV64.copyPC (entrySetPC base)) s trace t) :
    ObservedNativeRun base (link initial) s
      (trace.map (fun e => Event.entrySet (Discv5.EntrySet.RISCV64.copyAccess e))) t := by
  induction run with
  | done => exact .done _
  | next site member pc fetched decoded retired keeps rest ih =>
    exact .next (by rw [pc]; exact fun eq => copy_away entry site member (Option.some.inj eq))
      (.copy (.next site member pc fetched decoded retired keeps (.done _))) ih

theorem store_exact_observations {p : Placement} {initial s t : Machine} {base : Address}
    {trace : List Discv5.StoreBE.RISCV64.Access} (entry : Entry p initial base)
    (run : Discv5.StoreBE.RISCV64.Retires (storeBEPC base) s trace t) :
    ObservedNativeRun base (link initial) s (trace.map Event.storeBE) t := by
  induction run with
  | done => exact .done _
  | next site member pc fetched decoded retired keeps rest ih =>
    exact .next (by rw [pc]; exact fun eq => store_away entry site member (Option.some.inj eq))
      (.storeBE (.next site member pc fetched decoded retired keeps (.done _))) ih

theorem entry_exact_observations {p : Placement} {initial s t : Machine} {base stop : Address}
    {trace : List Discv5.EntrySet.RISCV64.Access} (entry : Entry p initial base)
    (run : Discv5.EntrySet.RISCV64.Replay (entrySetPC base) stop s trace t) :
    ObservedNativeRun base (link initial) s (trace.map Event.entrySet) t := by
  induction run with
  | done => exact .done _
  | next i pc inside fetched decoded retired rest ih =>
    exact .next (by rw [pc]; exact fun eq => entry_away entry i (Option.some.inj eq))
      (.entrySet i pc fetched decoded retired) ih
  | copy offset linked pc inside callerLink executed returned rest ih =>
    simpa only [List.map_append,List.map_map,Function.comp_def] using
      (copy_exact_observations entry executed.retires).append ih

theorem Replay.exactObservations {p : Placement} {initial s t : Machine} {base : Address}
    {trace : List Event} (entry : Entry p initial base)
    (run : Replay p base (link initial) s trace t) :
    ObservedNativeRun base (link initial) s trace t := by
  induction run with
  | done => exact .done _
  | next i pc inside fetched decoded retired rest ih =>
    exact .next (by rw [pc]; exact fun eq => inside (Option.some.inj eq))
      (.caller i pc fetched decoded retired) ih
  | entrySet offset call pc inside callerLink ready executed returned rest ih =>
    exact (entry_exact_observations entry executed.1).append ih
  | storeBE pc inside callerLink ready executed returned rest ih =>
    exact (store_exact_observations entry executed.retires).append ih

theorem ObservedNativeRun.remaining {base stop : Address} {s t u : Machine} {trace : List Event} {n : Nat}
    (full : ObservedNativeRun base stop s trace t) (done : t.regs.get? .PC = some stop)
    (prefixRun : NativeRun stop s n u) :
    ObservedNativeRun base stop u (trace.drop n) t := by
  induction full generalizing n u with
  | done =>
    cases prefixRun with
    | done => exact .done _
    | next inside first rest => exact (inside done).elim
  | next inside first rest ih =>
    cases prefixRun with
    | done => exact .next inside first rest
    | next _ step tail =>
      have same := first.step.deterministic step
      cases same
      simpa only [List.drop_succ_cons] using ih done tail

end Discv5.SetEndpoint.RISCV64
