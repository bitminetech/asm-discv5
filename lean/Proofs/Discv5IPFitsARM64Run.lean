import Proofs.Discv5IPFitsARM64Count
import Proofs.Discv5IPFitsARM64Finish

namespace Discv5.IPFits.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (write_same)

set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

def slotList (s : State) : List Slot := List.ofFn (fun i : Fin slots => slot s i.val)

def slotFold (s : State) (offset : Nat) (counts : Counts) : Counts :=
  ((slotList s).drop offset).foldl (countSlot (policy s) (candidate s) (s.readReg64 .x2) (s.readReg64 .x3)) counts

theorem slotFold_step (s : State) (i : Nat) (listed : i < slots) (counts : Counts) :
    slotFold s i counts = slotFold s (i + 1) (nextCounts s i counts) := by
  unfold slotFold
  have inside : i < (slotList s).length := by simpa [slotList] using listed
  rw [List.drop_eq_getElem_cons inside]
  simp [slotList, List.getElem_ofFn, nextCounts]

theorem slotFold_done (s : State) (counts : Counts) : slotFold s slots counts = counts := by
  unfold slotFold
  rw [List.drop_eq_nil_iff.mpr (by simp [slotList])]
  rfl

noncomputable def scanTrace (s : State) (i : Nat) : Nat → List Access
  | 0 => []
  | n + 1 => slotRoundTrace s i ++ scanTrace s (i + 1) n

theorem scan_loop {initial : State} (lan : LANCall.Checked) (pre : CheckedPrefix) (entry : Entry initial)
    (remaining : Nat) {s : State} {i : Nat} {counts : Counts}
    (listed : i < slots) (fuel : remaining + i + 1 = slots)
    (cursor : Cursor initial 30 s) (args : LoopArgs initial s i counts) :
    ∃ t trace, Replay initial.pc (returnPC initial) s trace t ∧
      Cursor initial 56 t ∧ LoopArgs initial t slots (slotFold initial i counts) ∧
      trace.length ≤ 204 * (remaining + 1) ∧ TraceGranted initial trace ∧
      trace = scanTrace initial i (remaining + 1) := by
  induction remaining generalizing i s counts with
  | zero =>
    obtain ⟨t, trace, walked, next, a, bound, safe, seen⟩ := slot_round lan pre entry cursor listed args
    have exit : ¬ i + 1 < slots := by omega
    have finished : i + 1 = slots := by omega
    have c56 : Cursor initial 56 t := by simpa only [if_neg exit] using next
    have a := (show i + 1 = slots from finished) ▸ a
    rw [slotFold_step _ _ listed, finished, slotFold_done]
    exact ⟨t, trace, walked, c56, a, bound, safe, by simp [scanTrace, seen]⟩
  | succ n ih =>
    obtain ⟨u, first, prefixRun, next, a, bound, safe, seen⟩ := slot_round lan pre entry cursor listed args
    have enough : i + 1 < slots := by omega
    have nextFuel : n + (i + 1) + 1 = slots := by omega
    have loop : Cursor initial 30 u := by simpa only [if_pos enough] using next
    obtain ⟨t, tail, suffix, endCursor, final, tailBound, tailSafe, tailSeen⟩ := ih enough nextFuel loop a
    rw [slotFold_step _ _ listed]
    refine ⟨t, _, prefixRun.append suffix, endCursor, final, ?_, safe.append tailSafe, by simp [scanTrace, seen, tailSeen]⟩
    rw [List.length_append]
    omega

def acceptTrace (s : State) : List Access := [event s.pc 65] ++ finishTrace s

theorem accept_bounded {initial s : State} (entry : Entry initial) (cursor : Cursor initial 65 s) :
    ∃ t trace, Replay initial.pc (returnPC initial) s trace t ∧ Restored initial t ∧
      t.readReg64 .x0 = 1 ∧ trace.length = 8 ∧ TraceGranted initial trace ∧ trace = acceptTrace initial := by
  obtain ⟨one, next⟩ := cursor.constantAt (j := 66) entry 0 1 rfl (by decide) rfl rfl
  obtain ⟨t, tail, restored, result⟩ := finish entry next
  exact ⟨t, _, one.append tail, restored, result.trans (write_same _ _ _ _ (by decide)), rfl,
    (TraceGranted.plain entry 65).append (finish_granted entry), rfl⟩

theorem bypass_model (s : State) :
    (policy s).bypass (candidate s) = (limitsDisabled s || bypassLAN s) := by
  unfold Policy.bypass limitsDisabled bypassLAN
  rw [Bool.and_comm ((policy s).tableLimit == 0)]

noncomputable def callTrace (s : State) : List Access :=
  prepareTrace s ++ limitsTrace s ++
    if limitsDisabled s then acceptTrace s
    else lanTrace s ++ (if bypassLAN s then acceptTrace s
    else policyTrace s ++ startTrace s ++ scanTrace s 0 slots ++ gatesTrace s (slotFold s 0 (0, 0)))

structure VerifiedRun (s t : State) (trace : List Access) : Prop where
  replay : Replay s.pc (returnPC s) s trace t
  restored : Restored s t
  result : t.readReg64 .x0 = ARM64.result s
  limit : trace.length ≤ 204 * slots + 96
  grants : TraceGranted s trace
  observations : trace = callTrace s

theorem verified_run (lan : LANCall.Checked) (pre : CheckedPrefix) {initial : State} (entry : Entry initial) :
    ∃ t trace, VerifiedRun initial t trace := by
  obtain ⟨head, prep, prepared, c12, args, prepLen, prepSafe, prepSeen⟩ := prepare_arguments entry
  obtain ⟨current, guard, guarded, atGate, currentArgs, guardLen, guardSafe, guardSeen⟩ := limits_guard entry c12 args
  have leading := prepared.append guarded
  have leadingSafe := prepSafe.append guardSafe
  cases disabled : limitsDisabled initial with
  | true =>
    have decideGate : Cursor initial 65 current := by simpa only [disabled, if_true] using atGate
    obtain ⟨t, tail, returned, restored, one, tailLen, tailSafe, tailSeen⟩ := accept_bounded entry decideGate
    have bypass : (policy initial).bypass (candidate initial) = true := by rw [bypass_model, disabled]; rfl
    have expected : result initial = 1 := by
      simp [result, reference, show (policy initial).bypass (endpoint initial.mem (candidateBase initial)) = true from bypass]
    refine ⟨t, _, leading.append returned, restored, one.trans expected.symm, ?_, leadingSafe.append tailSafe, by simp [callTrace, disabled, prepSeen, guardSeen, tailSeen, List.append_assoc]⟩
    simp only [List.length_append]
    omega
  | false =>
    have decideGate : Cursor initial 16 current := by simpa only [disabled, if_false] using atGate
    obtain ⟨v, lanTrace, lanRun, onLAN, lanArgs, lanBound, lanSafe, lanSeen⟩ := candidate_lan lan entry decideGate currentArgs
    have withLAN := leading.append lanRun
    have withLANSafe := leadingSafe.append lanSafe
    cases subnet : bypassLAN initial with
    | true =>
      have bypass : (policy initial).bypass (candidate initial) = true := by rw [bypass_model, subnet]; simp
      have c65 : Cursor initial 65 v := by simpa only [subnet, if_true] using onLAN
      obtain ⟨t, tail, returned, restored, one, tailLen, tailSafe, tailSeen⟩ := accept_bounded entry c65
      have expected : result initial = 1 := by
        simp [result, reference, show (policy initial).bypass (endpoint initial.mem (candidateBase initial)) = true from bypass]
      refine ⟨t, _, withLAN.append returned, restored, one.trans expected.symm, ?_, withLANSafe.append tailSafe,
        by simp [callTrace, disabled, subnet, prepSeen, guardSeen, lanSeen, tailSeen, List.append_assoc]⟩
      simp only [List.length_append]
      omega
    | false =>
      have c21 : Cursor initial 21 v := by simpa only [subnet, if_false] using onLAN
      obtain ⟨w, bitTrace, prefixRun, c26, prefixArgs, bits, bitLen, prefixSafe, prefixSeen⟩ := policy_prefix entry c21 lanArgs
      obtain ⟨x, startTrace, configured, c30, loopArgs, startLen, startSafe, startSeen⟩ := start_loop entry c26 prefixArgs bits
      obtain ⟨y, scanTrace, scanned, c56, scanArgs, scanLen, scanSafe, scanSeen⟩ :=
        scan_loop lan pre entry (slots - 1) (by decide : 0 < slots) (by decide) c30 loopArgs
      have bound := foldl_bounds (policy initial) (candidate initial) (initial.readReg64 .x2) (initial.readReg64 .x3)
        (slotList initial) (0, 0) (by decide)
      have listLength : (slotList initial).length = slots := by simp [slotList]
      have a : (slotFold initial 0 (0, 0)).1 ≤ slots := by
        have first := bound.1
        rwa [listLength, Nat.zero_add] at first
      have b : (slotFold initial 0 (0, 0)).2 ≤ slots := Nat.le_trans bound.2 a
      obtain ⟨t, suffix, finished, restored, output, finalLen, finalSafe, finalSeen⟩ := result_gates entry c56 scanArgs a b
      have bypass : (policy initial).bypass (candidate initial) = false := by rw [bypass_model, disabled, subnet]; rfl
      have resultEq : result initial = (if within (policy initial) (slotFold initial 0 (0, 0)) then 1 else 0) := by
        have exactBypass : (policy initial).bypass (endpoint initial.mem (candidateBase initial)) = false := bypass
        simp [result, reference, exactBypass, slotFold, slotList, candidate]
      refine ⟨t, _, withLAN.append (prefixRun.append (configured.append (scanned.append finished))),
        restored, output.trans resultEq.symm, ?_,
        withLANSafe.append (prefixSafe.append (startSafe.append (scanSafe.append finalSafe))), by
          have allSlots : slots - 1 + 1 = slots := by decide
          rw [allSlots] at scanSeen
          simp [callTrace, disabled, subnet, prepSeen, guardSeen, lanSeen, prefixSeen, startSeen,
            scanSeen, finalSeen, List.append_assoc]⟩
      simp only [List.length_append]
      change scanTrace.length ≤ 204 * slots at scanLen
      omega

theorem NativeReplay.unique {base stop : Address} {s a b : State} {left right : List Access}
    (first : NativeReplay base stop s left a) (returned : a.pc = stop)
    (second : NativeReplay base stop s right b) (otherReturned : b.pc = stop) : a = b ∧ left = right := by
  induction first generalizing b right with
  | done s =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | next _ inside => exact False.elim (inside returned)
  | next _ inside fetched _ ih =>
    cases second with
    | done => exact False.elim (inside otherReturned)
    | next _ _ otherFetched tail =>
      have same := Option.some.inj (fetched.symm.trans otherFetched)
      subst same
      obtain ⟨eq, trace⟩ := ih returned tail otherReturned
      exact ⟨eq, congrArg (_ :: ·) trace⟩

end Discv5.IPFits.ARM64
