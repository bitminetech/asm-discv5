import Requirements.Discv5CandidateFindX86_64
import Proofs.Discv5CandidateFindX86_64Run

namespace Discv5.CandidateFind.X86_64

open X86 Discv5.Baseline Discv5.Reference.CandidateFind

set_option maxRecDepth 5500

theorem match_prefix {base stop : Address} {s t u : Cpu} {canonical actual : List Access}
    (first : Replay base stop s canonical t) (returned : t.rip = stop)
    (second : Replay base stop s actual u) :
    actual.length ≤ canonical.length ∧
      (u.rip = stop → actual = canonical ∧ u = t) := by
  induction first generalizing actual u with
  | done s =>
    cases second with
    | done => exact ⟨Nat.le_refl 0, fun _ => ⟨rfl, rfl⟩⟩
    | next _ inside => exact False.elim (inside returned)
  | @next s t instr tail live inside fetched rest ih =>
    cases second with
    | done =>
      exact ⟨Nat.zero_le _, fun h => False.elim (inside h)⟩
    | next _ _ decoded other =>
      have same := Option.some.inj (fetched.symm.trans decoded)
      cases same
      obtain ⟨length, complete⟩ := ih returned other
      refine ⟨Nat.succ_le_succ length, fun h => ?_⟩
      obtain ⟨traceEq, endEq⟩ := complete h
      exact ⟨congrArg (_ :: ·) traceEq, endEq⟩

theorem post {a : Authority} {s t : Cpu} {trace : List Access}
    (callee : CheckedCompare) (entry : Entry a s) (done : Completed s t trace) :
    trace = wholeTrace s ∧ ABIFrame s t ∧ Frame s t.mem ∧ ambient t = ambient s ∧ Returned s t := by
  obtain ⟨known, replay, restored, frame, effects, reference⟩ := run_call callee entry
  obtain ⟨traceEq, stateEq⟩ := (match_prefix replay restored.1 done.1).2 done.2
  exact ⟨traceEq, stateEq.symm ▸ restored, stateEq.symm ▸ frame, stateEq.symm ▸ effects, stateEq.symm ▸ reference⟩

theorem blend_length (base : Address) (sites : List CalleeSite) (loads : List DataRead) :
    (blend base sites loads).length = sites.length := by
  induction sites generalizing loads with
  | nil => rfl
  | cons i rest ih =>
    unfold blend
    split <;> simp [ih]

theorem compare_length (base left right stackAddr : Address) :
    (compareEvents base left right stackAddr).length = 295 := by
  unfold compareEvents
  rw [blend_length, Discv5.Model.ByteEqual.X86_64.callSites_length]

theorem scan_bound (s : Cpu) (i fuel : Nat) : (scanTrace s i fuel).length ≤ fuel * 307 + 3 := by
  induction fuel generalizing i with
  | zero => simp [scanTrace, guardTrace]
  | succ fuel ih =>
    have prefixLength : (guardTrace s).length = 2 := rfl
    have probeLength : (probeTrace s i).length = 305 := by
      unfold probeTrace
      simp only [List.length_append, List.length_cons, List.length_nil, compare_length]
      split <;> rfl
    by_cases matched : idMatches (request s) (slotData s) i = true
    · simp only [scanTrace, matched, if_true, List.length_append, prefixLength, probeLength, List.length_nil]
      omega
    · have rest := ih (i + 1)
      simp only [scanTrace, if_neg matched, List.length_append, prefixLength, probeLength]
      omega

theorem whole_bound {a : Authority} {s : Cpu} (entry : Entry a s) : (wholeTrace s).length ≤ bound := by
  have pre : (prepareTrace s).length = 10 := rfl
  have fin : (finishTrace s).length = 8 := rfl
  have middle := scan_bound s 0 (count s)
  have count := entry.countLimit
  simp only [wholeTrace, List.length_append, pre, fin, bound]
  omega

end Discv5.CandidateFind.X86_64
