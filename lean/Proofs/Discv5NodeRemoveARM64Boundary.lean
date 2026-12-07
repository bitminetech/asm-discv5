import Requirements.Discv5NodeRemoveARM64
import Proofs.Discv5NodeRemoveARM64Trace

namespace Discv5.Requirements.NodeRemove.ARM64
open Arm64 Discv5.Baseline Discv5.Model.NodeRemove.ARM64
open Discv5.Reference.NodeCount (Slot slotSize slotAddress slots)
open Discv5.Reference.NodeRemove (promoted scan scan_congr scan_index qualifies stores promoteStores)

set_option maxRecDepth 5000

theorem post {s final : State} {trace : List Observation} (entry : Entry s)
    (execution : Completed s final trace) :
    trace = expectedTrace s (nodeIndex s) ∧
      final.mem = (referenceWrites s).foldl applyStore s.mem ∧ Preserves s final := by
  obtain ⟨known, replay, returned, ref⟩ := run_call entry.call
  have same {u v w : State} {l k : List Observation}
      (x : Replay s.pc u l v) (pc : v.pc = link s)
      (y : Replay s.pc u k w) (wc : w.pc = link s) : l = k ∧ v = w := by
    induction x generalizing w k with
    | done u =>
      cases y with
      | done => exact ⟨rfl, rfl⟩
      | next site here => exact False.elim (entry.returnOutside site (pc.symm.trans here))
    | @next u v l site here live fetched next ih =>
      cases y with
      | done => exact False.elim (entry.returnOutside site (wc.symm.trans here))
      | next otherSite _ _ otherFetched otherTail =>
        have instEq := Option.some.inj (fetched.symm.trans otherFetched)
        have stateEq : (program s.pc).evalInst instructions[site.val]! u =
            (program s.pc).evalInst instructions[otherSite.val]! u :=
          congrArg (fun op => (program s.pc).evalInst op u) instEq
        obtain ⟨traceEq, finalEq⟩ := ih pc (stateEq.symm ▸ otherTail) wc
        exact ⟨by rw [instEq, traceEq], finalEq⟩
  obtain ⟨traceEq, finalEq⟩ := same execution.1 execution.2 replay.raw returned
  exact ⟨traceEq, finalEq.symm ▸ ref, finalEq.symm ▸ replay.kept⟩

theorem trace_bound (s : State) : (expectedTrace s (nodeIndex s)).length ≤ bound := by
  have middle := scanTrace_bound s.pc (tableBase s)
    (slotAt (clear s) (tableBase s)) (initialBucket s) 0 slots
  unfold expectedTrace
  split
  · cases promoted (inputData s) (nodeIndex s) <;>
      simp only [prefixTrace, scanStartTrace, noAccess, finishTrace, Option.map_none,
        Option.map_some, List.length_append, List.length_cons, List.length_nil, List.length_map, bound] <;> omega
  · simp [prefixTrace, noAccess, bound]

theorem replay_native {initial s final : State} {trace : List Observation}
    (entry : Entry initial) (run : Replay initial.pc s trace final) :
    NativePrefix initial trace.length s final := by
  induction run with
  | done => exact .done _
  | next site here live fetch _ ih =>
    exact .step (fun returned => entry.returnOutside site (returned.symm.trans here))
      (.exec live fetch) ih

private theorem no_hooks (base pc : Address) : (program base).externAt? pc = none := rfl

theorem prefix_matches {initial s final reached : State} {trace : List Observation} {n : Nat}
    (run : FramedReplay initial.pc s trace final) (returned : final.pc = link initial)
    (running : final.status = .Running) (execution : NativePrefix initial n s reached)
    (outside : ∀ e ∈ trace, ∀ a, ¬ (tableExtent (tableBase initial)).Contains a → OutsideEvent e a) :
    n ≤ trace.length ∧ Preserves s reached ∧ reached.status = .Running ∧
      (∀ a, ¬ (tableExtent (tableBase initial)).Contains a → reached.mem.cells a = s.mem.cells a) := by
  have deterministic {a b c : State}
      (one : Step (program initial.pc) a b) (two : Step (program initial.pc) a c) : b = c := by
    cases one <;> cases two <;> simp_all [no_hooks]
  induction run generalizing reached n with
  | done =>
    cases execution with
    | done => exact ⟨Nat.le_refl 0, .refl _, running, fun _ _ => rfl⟩
    | step inside => exact False.elim (inside returned)
  | @next s mid final event tail step frame cells _ ih =>
    cases step with
    | next site here live fetched endStep =>
      cases endStep
      cases execution with
      | done => exact ⟨Nat.zero_le _, .refl _, live, fun _ _ => rfl⟩
      | step _ retired suffix =>
        have eq := deterministic (.exec live fetched) retired
        obtain ⟨bound, kept, alive, rest⟩ := ih returned running (eq.symm ▸ suffix)
          (fun e found => outside e (List.mem_cons_of_mem _ found))
        exact ⟨Nat.succ_le_succ bound, frame.trans kept, alive,
          fun a h => (rest a h).trans (cells a (outside _ List.mem_cons_self a h))⟩

theorem allowed_fetch {s final : State} {trace : List Observation} (entry : Entry s)
    (run : Completed s final trace) (event : Observation) (found : event ∈ trace) :
    s.mem.canExec event.1 4 = true ∧ span (codeExtent s.pc) event.1 4 := by
  have site_of {u v : State} {l : List Observation} (run : Replay s.pc u l v)
      (found : event ∈ l) : ∃ site : Fin 32, event.1 = sitePC s.pc site := by
    induction run with
    | done => simp at found
    | next site here _ _ _ ih =>
      rcases List.mem_cons.mp found with current | later
      · exact ⟨site, (congrArg Prod.fst current).trans here⟩
      · exact ih later
  obtain ⟨site, address⟩ := site_of run.1 found
  rw [address]
  exact ⟨(entry.call.start.loaded site).2.1, fun _ h => codeByte entry.call.codeValid site h⟩

theorem TableSpan {s : State} (entry : Entry s) {i off width : Nat}
    (index : i < slots) (size : off + width ≤ slotSize) :
    span (tableExtent (tableBase s)) (slotAddress (tableBase s) i + BitVec.ofNat 64 off) width := by
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact slotInside entry.call.tableValid index (by omega)

theorem promotion_allowed {s : State} (entry : Entry s) {i : Nat} (inside : i < slots)
    (access : Access)
    (member : access ∈ (finishTrace s.pc (scratch s) (some (slotAddress (tableBase s) i))).filterMap Prod.snd) :
    Allowed s access := by
  simp [finishTrace, noAccess_empty] at member
  have grants := entry.call.write i inside
  rcases member with h | h | h | h | h <;> subst access
  · exact ⟨grants.marker, .inl rfl, TableSpan entry inside (off := 104) (by decide)⟩
  · exact ⟨grants.live, .inl rfl, TableSpan entry inside (off := 106) (by decide)⟩
  · exact ⟨grants.fails, .inl rfl, TableSpan entry inside (off := 107) (by decide)⟩
  · exact ⟨entry.call.nowRead, .inr rfl, .inl (fun _ h =>
      scratchByte entry.call.scratchValid (off := 24) (by omega))⟩
  · exact ⟨grants.check, .inr rfl, TableSpan entry inside (off := 128) (by decide)⟩

theorem allowed_access {s : State} (entry : Entry s) (access : Access)
    (member : access ∈ (expectedTrace s (nodeIndex s)).filterMap Prod.snd) : Allowed s access := by
  rw [expectedTrace, List.filterMap_append, List.mem_append] at member
  rcases member with header | body
  · simp [prefixTrace, noAccess_empty] at header
    rcases header with h | h | h <;> subst access
    all_goals rw [entry.call.selected]
    · exact ⟨entry.call.markerRead _ entry.call.inside, .inl rfl,
        .inr (TableSpan entry entry.call.inside (off := 104) (by decide))⟩
    · exact ⟨entry.call.bucketRead _ entry.call.inside, .inl rfl,
        .inr (TableSpan entry entry.call.inside (off := 105) (by decide))⟩
    · exact ⟨(entry.call.write _ entry.call.inside).marker, .inl rfl,
        TableSpan entry entry.call.inside (off := 104) (by decide)⟩
  · by_cases h : initialMarker s = 1#8
    · rw [if_pos h, List.filterMap_append, List.filterMap_append, List.mem_append, List.mem_append] at body
      rcases body with (header | rounds) | finish
      · have equal : access = .read (scratch s + 8#64) 8 := by
          simpa [scanStartTrace, noAccess_empty] using header
        subst access
        exact ⟨entry.call.stateRead, .inr rfl, .inl (fun _ within =>
          scratchByte entry.call.scratchValid (off := 8) (by omega))⟩
      · obtain ⟨i, inside, mark | label | age⟩ :=
          scanTrace_reads _ _ _ _ 0 slots (by simp) access rounds
        all_goals subst access
        · exact ⟨entry.call.markerRead i inside, .inl rfl,
            .inr (TableSpan entry inside (off := 104) (by decide))⟩
        · exact ⟨entry.call.bucketRead i inside, .inl rfl,
            .inr (TableSpan entry inside (off := 105) (by decide))⟩
        · exact ⟨entry.call.addedRead i inside, .inr rfl,
            .inr (TableSpan entry inside (off := 120) (by decide))⟩
      · generalize choice : promoted (inputData s) (nodeIndex s) = result at finish
        cases result with
        | none => simp [finishTrace, noAccess_empty] at finish
        | some i =>
          have memberEq := (initialMarker_eq entry.call).symm.trans h
          unfold promoted at choice
          dsimp only at choice
          simp only [memberEq, if_true] at choice
          exact promotion_allowed entry (scan_index choice) access finish
    · simp [h, noAccess_empty] at body

theorem outside_event {s : State} (entry : Entry s) (event : Observation)
    (found : event ∈ expectedTrace s (nodeIndex s)) (a : Address)
    (h : ¬ (tableExtent (tableBase s)).Contains a) : OutsideEvent event a := by
  unfold OutsideEvent
  cases eq : event.2 with
  | none => trivial
  | some access =>
    cases access with
    | read => trivial
    | write p width =>
      have allowed := allowed_access entry _ (List.mem_filterMap.mpr ⟨event, found, eq⟩)
      intro j hj same
      exact h (same ▸ allowed.2.2 j hj)

end Discv5.Requirements.NodeRemove.ARM64
