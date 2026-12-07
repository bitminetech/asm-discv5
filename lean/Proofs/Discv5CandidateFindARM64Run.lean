import Proofs.Discv5CandidateFindARM64Probe
import Proofs.Discv5CandidateFindARM64Restore

namespace Discv5.CandidateFind.ARM64

open Arm64 Discv5.Baseline Discv5.Reference.CandidateFind

set_option maxRecDepth 5500

def scanTrace (s : State) (i : Nat) : Nat → List Access
  | 0 => guardTrace s ++ [event s.pc 25]
  | fuel + 1 => guardTrace s ++ probeTrace s i ++
      if idMatches (request s) (slotData s) i then [] else scanTrace s (i + 1) fuel

def rangeResult (s : State) (i fuel : Nat) : Address :=
  (((List.range' i fuel).find? (idMatches (request s) (slotData s))).map (slotAddress (lookup s))).getD 0

theorem scan_to_result {initial : State} (callee : CheckedCompare) (entry : Entry initial) {s : State} (i fuel : Nat)
    (enough : i + fuel = count initial) (ready : LoopState initial s 10 i) :
    ∃ t, Replay initial.pc (returnPC initial) s (scanTrace initial i fuel) t ∧
      Cursor initial 26 t ∧ t.readReg64 .x0 = rangeResult initial i fuel := by
  induction fuel generalizing i s with
  | zero =>
    obtain ⟨a, guard, afterGuard⟩ := read_guard entry ready (by omega)
    have stop : ¬ i < count initial := by omega
    rw [if_neg stop] at afterGuard
    have zero := afterGuard.cursor.constantAt (j := 26) entry 0 0 (by decide) (by decide) rfl rfl
    exact ⟨_, guard.append zero.1, zero.2,
      Discv5.Model.NodeCount.ARM64.write_same a 0 _ _ (by decide)⟩
  | succ fuel ih =>
    have listed : i < count initial := by omega
    obtain ⟨a, guard, afterGuard⟩ := read_guard entry ready (by omega)
    rw [if_pos listed] at afterGuard
    obtain ⟨b, examined, found⟩ := probe callee entry listed afterGuard
    cases matched : idMatches (request initial) (slotData initial) i
    · rw [if_neg (by simp [matched])] at found
      obtain ⟨t, rest, finalCursor, value⟩ := ih (i + 1) (by omega) found
      refine ⟨t, ?_, finalCursor, ?_⟩
      · simpa [scanTrace, matched, List.append_assoc] using guard.append (examined.append rest)
      · simpa [rangeResult, List.range'_succ, List.find?_cons, matched] using value
    · rw [if_pos (by simp [matched])] at found
      refine ⟨b, ?_, found.1, ?_⟩
      · simpa [scanTrace, matched, List.append_assoc] using guard.append examined
      · simpa [rangeResult, List.range'_succ, List.find?_cons, matched] using found.2

def wholeTrace (s : State) : List Access :=
  prepareTrace s ++ scanTrace s 0 (count s) ++ finishTrace s

theorem run_call {s : State} (callee : CheckedCompare) (entry : Entry s) :
    ∃ t, Replay s.pc (returnPC s) s (wholeTrace s) t ∧ Restored s t ∧
      t.readReg64 .x0 = result (lookup s) (request s) (slotData s) (count s) := by
  obtain ⟨a, head, first⟩ := prepare entry
  obtain ⟨b, visited, restore, value⟩ := scan_to_result callee entry 0 (count s) (by omega) first
  obtain ⟨t, tail, complete, returned⟩ := finish entry restore
  refine ⟨t, (head.append visited).append tail, complete, returned.trans ?_⟩
  simpa [rangeResult, result, find, List.range_eq_range'] using value

end Discv5.CandidateFind.ARM64
