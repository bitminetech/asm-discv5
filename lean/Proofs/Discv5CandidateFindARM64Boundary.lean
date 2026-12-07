import Requirements.Discv5CandidateFindARM64
import Proofs.Discv5CandidateFindARM64Run

namespace Discv5.CandidateFind.ARM64

open Arm64 Discv5.Baseline Discv5.Reference.CandidateFind
open Discv5.Bucket.ARM64 (setupTrace saveTrace savedBytes saved_length)
open Discv5.Copy.ARM64 (writeBytes_allPerm)

set_option maxRecDepth 5500

theorem match_prefix {base stop : Address} {s t u : State} {canonical actual : List Access}
    (first : Replay base stop s canonical t) (returned : t.pc = stop)
    (second : Replay base stop s actual u) :
    actual.length ≤ canonical.length ∧
      (u.pc = stop → actual = canonical ∧ u = t) := by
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

theorem post {s t : State} {trace : List Access} (callee : CheckedCompare) (entry : Entry s) (done : Completed s t trace) :
    trace = wholeTrace s ∧ Restored s t ∧ Returned s t := by
  obtain ⟨known, replay, restored, reference⟩ := run_call callee entry
  obtain ⟨traceEq, stateEq⟩ := (match_prefix replay restored.returnPC done.1).2 done.2
  exact ⟨traceEq, stateEq.symm ▸ restored, stateEq.symm ▸ reference⟩

theorem outside_post {s t : State} (entry : Entry s) (restored : Restored s t) : OutsideStack s t := by
  intro p outside
  rw [restored.memory, spilled]
  exact stack_prefix_outside entry (by rw [saved_length]; decide) outside

theorem perm_post {s t : State} (restored : Restored s t) (p : Address) :
    t.mem.perm p = s.mem.perm p := by
  rw [restored.memory]
  exact Discv5.StoreBE.ARM64.writeBytes_perm s.mem (stack s).base p (savedBytes s 6)

theorem abi_post {s t : State} (restored : Restored s t) : ABIFrame s t := by
  refine ⟨restored.returnPC, restored.stack, restored.live, ?_⟩
  intro r kept
  have classify : ∀ r : BitVec 5, preserveReg r = true →
      clobbered r = false ∨ (19 ≤ r.toNat ∧ r.toNat ≤ 30) := by decide +kernel
  rcases classify r kept with fresh | saved
  · exact restored.preserved.registers r fresh
  · exact restored.registers r saved.1 saved.2

theorem scan_bound (s : State) (i fuel : Nat) : (scanTrace s i fuel).length ≤ fuel * 242 + 4 := by
  induction fuel generalizing i with
  | zero => simp [scanTrace, guardTrace]
  | succ fuel ih =>
    have prefixLength : (guardTrace s).length = 3 := rfl
    have probeLength : (probeTrace s i).length = 239 := by
      unfold probeTrace
      simp only [List.length_append, List.length_cons, List.length_nil, compareEvents_length]
      split <;> rfl
    by_cases matched : idMatches (request s) (slotData s) i = true
    · simp only [scanTrace, matched, if_true, List.length_append, prefixLength,
        probeLength, List.length_nil]
      omega
    · have rest := ih (i + 1)
      simp only [scanTrace, if_neg matched, List.length_append, prefixLength, probeLength]
      omega

theorem whole_bound {s : State} (entry : Entry s) : (wholeTrace s).length ≤ bound := by
  have pre : (prepareTrace s).length = 10 := rfl
  have fin : (finishTrace s).length = 7 := rfl
  have middle := scan_bound s 0 (count s)
  have count := entry.countLimit
  simp only [wholeTrace, List.length_append, pre, fin, bound]
  omega

end Discv5.CandidateFind.ARM64
