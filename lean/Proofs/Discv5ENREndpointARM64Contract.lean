import Proofs.Discv5ENREndpointARM64Output

namespace Discv5.ENREndpoint.ARM64

open Arm64 Discv5.Baseline
open Discv5.Zero.ARM64 (Within allPerm_split)

set_option linter.unusedSimpArgs false

theorem expected_bound (r : RecordFields) : (route r).length ≤ 23 := by
  unfold route tail6 portTail reject6
  repeat' split
  all_goals decide

private theorem exec_byte (memory : Memory) (a : Addr) (i : Nat) (fits : i < 4)
    (allowed : memory.canExec a 4 = true) : memory.canExec (a + BitVec.ofNat 64 i) 1 = true := by
  unfold Memory.canExec at allowed ⊢
  rw [show (4 : Nat) = i + (1 + (4 - (i + 1))) by omega, allPerm_split, allPerm_split] at allowed
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).2).1

private theorem dataSpan {s : State} (entry : Entry s) (off w : Nat) (lo : 80 ≤ off) (hi : off + w ≤ 128) :
    (∀ i < w, (input s).Contains (source s + BitVec.ofNat 64 off + BitVec.ofNat 64 i)) ∧
    s.mem.canRead (source s + BitVec.ofNat 64 off) w = true := by
  refine ⟨?_, (inputSlice entry (Frame.refl _ _) off w lo hi).1⟩
  intro i fit
  have address : source s + BitVec.ofNat 64 off + BitVec.ofNat 64 i =
      (input s).base + BitVec.ofNat 64 (off + i - 80) := by
    change source s + BitVec.ofNat 64 off + BitVec.ofNat 64 i =
      source s + 80#64 + BitVec.ofNat 64 (off + i - 80)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc,
      show 80#64 = BitVec.ofNat 64 80 from rfl, ← BitVec.ofNat_add,
      show 80 + (off + i - 80) = off + i by omega]
  rw [address]
  exact region_offset (input s) (input_valid entry) _ (by change off + i - 80 < 48; omega)

private theorem outputSpan {s : State} (entry : Entry s) (off w : Nat) (fit : off + w ≤ 32) :
    (∀ i < w, (output s).Contains (destination s + BitVec.ofNat 64 off + BitVec.ofNat 64 i)) ∧
    s.mem.canWrite (destination s + BitVec.ofNat 64 off) w = true := by
  refine ⟨?_, outputSlice entry (Frame.refl _ _) off w fit⟩
  intro i inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact region_offset (output s) entry.outputValid _ (by change off + i < 32; omega)

theorem event_granted {s : State} (entry : Entry s) (i : Site) :
    Granted s (observationAt s i) := by
  refine ⟨List.getElem_mem (by exact i.isLt), ?_, ?_, ?_⟩
  · intro k fits
    have span : (code s).Contains (sitePC s.pc i + BitVec.ofNat 64 k) := by
      unfold sitePC
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact region_offset (code s) entry.codeValid _ (by change 4 * i.val + k < 124; have lim := i.isLt; omega)
    exact ⟨span, exec_byte _ _ _ fits (entry.loaded i).2.1⟩
  · intro a w actual
    change (match i.val with
      | 2 => some (source s + 120#64, 8)
      | 6 | 18 => some (source s + 88#64, 8)
      | 11 => some (source s + 80#64, 4)
      | 20 => some (source s + 112#64, 8)
      | 25 => some (source s + 96#64, 16)
      | _ => none) = some (a, w) at actual
    split at actual
    all_goals try contradiction
    all_goals
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj actual)
      first | exact dataSpan entry 120 8 (by decide) (by decide)
            | exact dataSpan entry 88 8 (by decide) (by decide)
            | exact dataSpan entry 80 4 (by decide) (by decide)
            | exact dataSpan entry 112 8 (by decide) (by decide)
            | exact dataSpan entry 96 16 (by decide) (by decide)
  · intro a w actual
    change (match i.val with
      | 0 => some (destination s, 16)
      | 1 | 26 => some (destination s + 16#64, 16)
      | 8 | 22 => some (destination s, 8)
      | 10 | 24 => some (destination s + 8#64, 8)
      | 12 => some (destination s + 16#64, 4)
      | _ => none) = some (a, w) at actual
    split at actual
    all_goals try contradiction
    all_goals
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj actual)
      first | exact outputSpan entry 16 16 (by decide)
            | exact outputSpan entry 8 8 (by decide)
            | exact outputSpan entry 16 4 (by decide)
            | simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
                using outputSpan entry 0 _ (by decide)

theorem native_first_unique {base stop : Addr} {s t u : State} {trace : List Observation}
    (run : Replay base stop s trace t) (returned : t.pc = stop)
    (other : StepsUntil (program base) (fun st => st.pc = stop) s u) (atLink : u.pc = stop) :
    u = t := by
  induction run generalizing u with
  | done =>
    cases other with
    | refl => rfl
    | step before _ _ => exact (before returned).elim
  | @next current _ i _ _ before fetched _ ih =>
    cases other with
    | refl => exact (before atLink).elim
    | step _ transition suffix =>
      have plain : (program base).externAt? current.pc = none := rfl
      cases transition with
      | exec _ fetched' =>
        cases Option.some.inj (fetched.symm.trans fetched')
        exact ih returned suffix atLink
      | halt_unmapped _ absent _ => simp [fetched] at absent
      | extern _ external _ _ => simp [plain] at external
      | extern_fault _ external _ => simp [plain] at external

def fullTrace (s : State) : List Observation :=
  (route (fields s.mem (source s))).map (observationAt s)

def Run (s t : State) : Prop :=
  Completed s t (fullTrace s) ∧ Frame (destination s) s.mem t.mem ∧ kept t = kept s ∧
    (t.readReg64 .x0, readEndpoint t.mem (destination s)) = reference (fields s.mem (source s))

theorem verified_run {s : State} (entry : Entry s) : ∃ t, Run s t := by
  obtain ⟨t, steps, atLink, memory, value⟩ := native_enr entry
  have state : t.status = .Running := (congrArg State.status steps.keep).trans entry.status
  refine ⟨t, ⟨steps.replay, atLink, state⟩, steps.frame, steps.keep, ?_⟩
  rw [value, memory, rendered_reference]

theorem expected_completed {s t : State} {events : List Observation} (entry : Entry s)
    (execution : Completed s t events) : Run s t ∧ events = fullTrace s := by
  obtain ⟨c, run⟩ := verified_run entry
  obtain ⟨rfl, events⟩ := execution.1.unique run.1.1 execution.2.1 run.1.2.1
  exact ⟨run, events⟩

theorem public_trace {a b : State} (pub : PublicEq a b) : fullTrace a = fullTrace b := by
  unfold fullTrace
  have routeEq : route (fields a.mem (source a)) = route (fields b.mem (source b)) := by
    unfold route tail6 portTail reject6
    rw [pub.layout4, pub.layout6, pub.specific6, pub.inherit4]
    by_cases h4 : (fields a.mem (source a)).port4 = 0#64
    · have k4 := pub.nonzero4.mp h4
      by_cases h6 : (fields a.mem (source a)).port6 = 0#64
      · simp only [if_pos h4, if_pos k4, if_pos h6, if_pos (pub.nonzero6.mp h6)]
      · simp only [if_pos h4, if_pos k4, if_neg h6, if_neg (fun h => h6 (pub.nonzero6.mpr h))]
    · have k4 : (fields b.mem (source b)).port4 ≠ 0#64 := fun h => h4 (pub.nonzero4.mpr h)
      by_cases h6 : (fields a.mem (source a)).port6 = 0#64
      · simp only [if_neg h4, if_neg k4, if_pos h6, if_pos (pub.nonzero6.mp h6)]
      · simp only [if_neg h4, if_neg k4, if_neg h6, if_neg (fun h => h6 (pub.nonzero6.mpr h))]
  rw [routeEq]
  apply List.map_inj_left.mpr
  intro i _
  unfold observationAt sitePC
  rw [pub.pc, pub.pointer, pub.target]

end Discv5.ENREndpoint.ARM64
