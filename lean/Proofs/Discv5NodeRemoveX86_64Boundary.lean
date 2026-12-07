import Requirements.Discv5NodeRemoveX86_64
import Proofs.Discv5NodeRemoveX86_64Call

namespace Discv5.Requirements.NodeRemove.X86_64
open X86 Discv5.Baseline Discv5.Model.NodeRemove.X86_64
open Discv5.Reference.NodeCount (slotAddress slotSize slots)
open Discv5.Reference.NodeRemove (promoted scan scan_index)

set_option maxRecDepth 6000

theorem post {a : Authority} {s final : Cpu} {trace : List Observation} (entry : Entry a s)
    (execution : Completed s final trace) :
    trace = expectedTrace s (nodeIndex s) ∧ final.regs.rsp = s.regs.rsp + 8#64 ∧
      final.mem = (referenceWrites s).foldl applyStore s.mem ∧ Preserves s final := by
  obtain ⟨known, replay, returned, stack, ref⟩ := run_call entry.call
  have same {u v w : Cpu} {l k : List Observation}
      (x : Replay s.rip u l v) (pc : v.rip = continuation s)
      (y : Replay s.rip u k w) (wc : w.rip = continuation s) : l = k ∧ v = w := by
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
        have stateEq : step (instructionAt site) u = step (instructionAt otherSite) u :=
          congrArg (fun op => step op u) instEq
        obtain ⟨traceEq, finalEq⟩ := ih pc (stateEq.symm ▸ otherTail) wc
        exact ⟨by rw [instEq, traceEq], finalEq⟩
  obtain ⟨traceEq, finalEq⟩ := same execution.1 execution.2 replay.raw returned
  exact ⟨traceEq, finalEq.symm ▸ stack, finalEq.symm ▸ ref, finalEq.symm ▸ replay.kept⟩

theorem trace_bound (s : Cpu) : (expectedTrace s (nodeIndex s)).length ≤ bound := by
  have middle := scanTrace_bound s.rip (tableBase s)
    (slotAt (clear s) (tableBase s)) (initialBucket s) 0 slots
  unfold expectedTrace
  split
  · cases promoted (inputData s) (nodeIndex s) <;>
      simp only [prefixTrace, scanStartTrace, noAccess, finishTrace, Option.map_none,
        Option.map_some, List.length_append, List.length_cons, List.length_nil, List.length_map, bound] <;> omega
  · simp [prefixTrace, noAccess, bound]

theorem replay_native {a : Authority} {initial s final : Cpu} {trace : List Observation}
    (entry : Entry a initial) (run : Replay initial.rip s trace final) :
    NativePrefix initial trace.length s final := by
  induction run with
  | done => exact .done _
  | next site here live fetch _ ih =>
    exact .next (fun returned => entry.returnOutside site (returned.symm.trans here))
      live fetch rfl ih

theorem prefix_matches {initial s final reached : Cpu} {trace : List Observation} {n : Nat}
    (run : FramedReplay initial.rip s trace final) (returned : final.rip = continuation initial)
    (running : final.ms = none) (execution : NativePrefix initial n s reached)
    (outside : ∀ e ∈ trace, ∀ a, ¬ (tableExtent (tableBase initial)).Contains a → OutsideEvent e a) :
    n ≤ trace.length ∧ Preserves s reached ∧ reached.ms = none ∧
      (∀ a, ¬ (tableExtent (tableBase initial)).Contains a → reached.mem.read a = s.mem.read a) := by
  induction run generalizing reached n with
  | done =>
    cases execution with
    | done => exact ⟨Nat.le_refl 0, rfl, running, fun _ _ => rfl⟩
    | next inside => exact False.elim (inside returned)
  | @next s mid final event tail stepRun frame cells stack _ ih =>
    cases stepRun with
    | next site here live fetched endStep =>
      cases endStep
      cases execution with
      | done => exact ⟨Nat.zero_le _, rfl, live, fun _ _ => rfl⟩
      | @next n _ next reached op inside awake decoded retired suffix =>
        have eq : step (instructionAt site) s = next := by
          rw [Option.some.inj (fetched.symm.trans decoded)]
          exact retired.symm
        obtain ⟨bound, kept, alive, rest⟩ := ih returned running (eq.symm ▸ suffix)
          (fun e found => outside e (List.mem_cons_of_mem _ found))
        exact ⟨Nat.succ_le_succ bound, frame.trans kept, alive,
          fun a h => (rest a h).trans (cells a (outside _ List.mem_cons_self a h))⟩

theorem allowed_fetch {authority : Authority} {s final : Cpu} {trace : List Observation}
    (entry : Entry authority s) (run : Completed s final trace) (event : Observation)
    (found : event ∈ trace) :
    ∃ site : Fin 31, event.1 = sitePC s.rip site ∧
      span (codeExtent s.rip) event.1 (instructionAt site).len ∧
      ∀ j < (instructionAt site).len, authority.exec (event.1 + BitVec.ofNat 64 j) ∧
        canonical (event.1 + BitVec.ofNat 64 j) = true := by
  have site_of {u v : Cpu} {l : List Observation} (run : Replay s.rip u l v)
      (found : event ∈ l) : ∃ site : Fin 31, event.1 = sitePC s.rip site := by
    induction run with
    | done => simp at found
    | next site here _ _ _ ih =>
      rcases List.mem_cons.mp found with current | later
      · exact ⟨site, (congrArg Prod.fst current).trans here⟩
      · exact ih later
  obtain ⟨site, address⟩ := site_of run.1 found
  have region : span (codeExtent s.rip) event.1 (instructionAt site).len := by
    rw [address]
    exact fun _ h => codeByte entry.call.codeValid site h
  exact ⟨site, address, region, fun j hj => entry.codeExec _ (region j hj)⟩

theorem tableSpan {authority : Authority} {s : Cpu} (entry : Entry authority s) {i off width : Nat}
    (index : i < slots) (size : off + width ≤ slotSize) :
    span (tableExtent (tableBase s)) (slotAddress (tableBase s) i + BitVec.ofNat 64 off) width :=
  fun _ j => tableByte entry.call index (by omega)

private theorem allowTableRead {authority : Authority} {s : Cpu} (entry : Entry authority s)
    {i off width : Nat} (index : i < slots) (size : off + width ≤ slotSize) (widthOk : width = 1 ∨ width = 8) :
    Allowed authority s (Access.read (slotAddress (tableBase s) i + BitVec.ofNat 64 off) width) := by
  have covered := tableSpan entry index size
  exact ⟨widthOk, .inr covered, fun j h => entry.tableRead _ (covered j h)⟩

private theorem allowTableWrite {authority : Authority} {s : Cpu} (entry : Entry authority s)
    {i off width : Nat} (index : i < slots) (size : off + width ≤ slotSize) (widthOk : width = 1 ∨ width = 8) :
    Allowed authority s (Access.write (slotAddress (tableBase s) i + BitVec.ofNat 64 off) width) := by
  have covered := tableSpan entry index size
  exact ⟨widthOk, covered, fun j h => entry.tableWrite _ (covered j h)⟩

private theorem allowScratchRead {authority : Authority} {s : Cpu} (entry : Entry authority s)
    {off : Nat} (width : off + 8 ≤ 32) :
    Allowed authority s (Access.read (scratch s + BitVec.ofNat 64 off) 8) := by
  have covered : span (scratchExtent s) (scratch s + BitVec.ofNat 64 off) 8 :=
    fun _ h => scratchByte entry.call (by omega)
  exact ⟨.inr rfl, .inl covered, fun j h => entry.scratchRead _ (covered j h)⟩

private theorem allowReturn {authority : Authority} {s : Cpu} (entry : Entry authority s) :
    Allowed authority s (Access.returnWord s.regs.rsp) :=
  ⟨rfl, fun _ h => entry.stackRead _ (regionByte _ entry.call.stackValid h)⟩

theorem promotion_allowed {authority : Authority} {s : Cpu} (entry : Entry authority s)
    (selected : Option Nat) (inside : ∀ i, selected = some i → i < slots) (access : Access)
    (member : access ∈ (finishTrace s.rip (scratch s) s.regs.rsp
      (selected.map (slotAddress (tableBase s)))).filterMap Prod.snd) :
    Allowed authority s access := by
  cases selected with
  | none =>
    simp [finishTrace, noAccess_empty] at member
    subst access
    exact allowReturn entry
  | some i =>
    simp [finishTrace, noAccess_empty] at member
    have slot := inside i rfl
    rcases member with h | h | h | h | h | h <;> subst access
    · exact allowTableWrite entry slot (off := 104) (by decide) (.inl rfl)
    · exact allowTableWrite entry slot (off := 106) (by decide) (.inl rfl)
    · exact allowTableWrite entry slot (off := 107) (by decide) (.inl rfl)
    · exact allowScratchRead entry (off := 24) (by decide)
    · exact allowTableWrite entry slot (off := 128) (by decide) (.inr rfl)
    · exact allowReturn entry

theorem allowed_access {authority : Authority} {s : Cpu} (entry : Entry authority s) (access : Access)
    (member : access ∈ (expectedTrace s (nodeIndex s)).filterMap Prod.snd) : Allowed authority s access := by
  rw [expectedTrace, List.filterMap_append, List.mem_append] at member
  rcases member with header | body
  · simp [prefixTrace, noAccess_empty] at header
    rcases header with h | h | h <;> subst access
    all_goals rw [entry.call.selected]
    · exact allowTableRead entry entry.call.inside (off := 104) (by decide) (.inl rfl)
    · exact allowTableRead entry entry.call.inside (off := 105) (by decide) (.inl rfl)
    · exact allowTableWrite entry entry.call.inside (off := 104) (by decide) (.inl rfl)
  · by_cases h : initialMarker s = 1#8
    · rw [if_pos h, List.filterMap_append, List.filterMap_append, List.mem_append, List.mem_append] at body
      rcases body with (header | rounds) | finish
      · have equal : access = .read (scratch s + 8#64) 8 := by
          simpa [scanStartTrace, noAccess_empty] using header
        subst access
        exact allowScratchRead entry (off := 8) (by decide)
      · obtain ⟨i, inside, mark | label | age⟩ := scanTrace_reads _ _ _ _ 0 slots (by simp) access rounds
        all_goals subst access
        · exact allowTableRead entry inside (off := 104) (by decide) (.inl rfl)
        · exact allowTableRead entry inside (off := 105) (by decide) (.inl rfl)
        · exact allowTableRead entry inside (off := 120) (by decide) (.inr rfl)
      · refine promotion_allowed entry (promoted (inputData s) (nodeIndex s)) ?_ _ finish
        intro i choice
        have memberEq := (initialMarker_eq entry.call).symm.trans h
        unfold promoted at choice
        dsimp only at choice
        simp only [memberEq, if_true] at choice
        exact scan_index choice
    · simp [h] at body
      subst access
      exact allowReturn entry

theorem outside_event {authority : Authority} {s : Cpu} (entry : Entry authority s) (event : Observation)
    (found : event ∈ expectedTrace s (nodeIndex s)) (a : Address)
    (h : ¬ (tableExtent (tableBase s)).Contains a) : OutsideEvent event a := by
  unfold OutsideEvent
  cases eq : event.2 with
  | none => trivial
  | some access =>
    cases access with
    | read | returnWord => trivial
    | write p width =>
      have allowed := allowed_access entry _ (List.mem_filterMap.mpr ⟨event, found, eq⟩)
      intro j hj same
      exact h (same ▸ allowed.2.1 j hj)

end Discv5.Requirements.NodeRemove.X86_64
