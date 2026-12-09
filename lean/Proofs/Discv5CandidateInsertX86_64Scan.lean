import Proofs.Discv5CandidateInsertX86_64CloserBranch

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def nearerAt (initial : Cpu) (index : Nat) : Bool :=
  nearer (identifier initial.mem (lookup initial)) (readNode initial.mem (node initial)) (readSlot initial initial index)

theorem nearer_test {initial s : Cpu} {i : Nat} (comparison : CloserReturned initial s i) :
    (s.regs.rax != 0#64) = nearerAt initial i := by
  unfold nearerAt
  rw [nearer_eq_closer, comparison.value]
  let value := Reference.Closer.compare (identifier initial.mem (node initial))
    (identifier initial.mem (slot initial i)) (identifier initial.mem (lookup initial))
  change (!(value == 0#64)) = (value == 1#64)
  unfold value Reference.Closer.compare
  dsimp
  split <;> rfl

def remainingPosition (initial : Cpu) (index fuel : Nat) : Nat :=
  index + ((List.range' index fuel).takeWhile (fun i => !nearerAt initial i)).length

theorem position_model (initial : Cpu) :
    remainingPosition initial 0 (count initial) =
      position (identifier initial.mem (lookup initial)) (readNode initial.mem (node initial)) (active initial initial) := by
  unfold remainingPosition position active count countAddress
  rw [List.takeWhile_map, List.length_map, List.range_eq_range']
  simp only [Nat.zero_add]
  rfl

theorem scanOrder {a : Authority} {initial s : Cpu} {i fuel : Nat}
    (entry : Entry a initial) (start : ScanState initial s 24 i) (remaining : i + fuel = count initial) :
    ∃ t trace, NativeTrace initial.rip (continuation initial) s trace t ∧
      ScanState initial t 35 (remainingPosition initial i fuel) ∧ trace.length ≤ 62 * fuel + 2 := by
  induction fuel generalizing i s with
  | zero =>
    obtain ⟨t, guard, done⟩ := scanGuard entry start (by omega)
    have exhausted : ¬i < count initial := by omega
    rw [if_neg exhausted] at done
    exact ⟨t, _, NativeTrace.ofReplay guard, by simpa [remainingPosition, List.range'] using done, by simp [scanGuardTrace]⟩
  | succ fuel ih =>
    have inside : i < count initial := by omega
    obtain ⟨u, guard, afterGuard⟩ := scanGuard entry start (by omega)
    rw [if_pos inside] at afterGuard
    obtain ⟨v, setup, ready⟩ := closerSetup entry inside afterGuard
    obtain ⟨call, _, _, _⟩ := enter_closer entry ready
    obtain ⟨w, ctrace, closer, returned, cbound, _⟩ := closerPost entry inside ready
    obtain ⟨x, branch, branched⟩ := closerBranch entry returned
    have decision := nearer_test returned
    rw [decision] at branched
    cases hit : nearerAt initial i with
    | true =>
      simp only [hit, if_true] at branched
      refine ⟨x, _, (NativeTrace.ofReplay guard).append ((NativeTrace.ofReplay setup).append
        ((NativeTrace.ofReplay call).append (closer.append (NativeTrace.ofReplay branch)))), ?_, ?_⟩
      · simpa [remainingPosition, List.range'_succ, hit] using branched
      · simp only [List.length_append, List.length_cons, List.length_nil, scanGuardTrace, closerSetupTrace,
          closerBranchTrace] at *
        omega
    | false =>
      simp only [hit, Bool.false_eq_true, if_false] at branched
      obtain ⟨y, advance, next⟩ := scanAdvance entry branched
      obtain ⟨z, tail, later, done, tbound⟩ := ih next (by omega)
      have idx : remainingPosition initial i (fuel + 1) = remainingPosition initial (i + 1) fuel := by
        simp [remainingPosition, List.range'_succ, hit]
        omega
      refine ⟨z, _, (NativeTrace.ofReplay guard).append ((NativeTrace.ofReplay setup).append
        ((NativeTrace.ofReplay call).append (closer.append ((NativeTrace.ofReplay branch).append
          ((NativeTrace.ofReplay advance).append later))))), idx.symm ▸ done, ?_⟩
      simp only [List.length_append, List.length_cons, List.length_nil, scanGuardTrace, closerSetupTrace,
        closerBranchTrace, scanAdvanceTrace] at *
      omega

end Discv5.CandidateInsert.X86_64
