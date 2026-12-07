import Proofs.Discv5CandidateInsertARM64Accept

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline

theorem localCheck_length (initial : State) : (localCheckEvents initial).length = 230 := by
  unfold localCheckEvents
  rw [List.length_cons, List.length_map, Discv5.Model.ByteEqual.ARM64.callTrace_length]

theorem findTrace_bound {initial s : State} (entry : Entry initial) (ready : FindReady initial s) :
    (findTrace initial s).length ≤ 3894 := by
  have inner := Discv5.CandidateFind.ARM64.whole_bound (find_ready_entry entry ready)
  unfold findTrace
  change (Discv5.CandidateFind.ARM64.wholeTrace (findEnter initial s)).length + 1 ≤ 3894
  change _ ≤ 3893 at inner
  omega

private theorem copy_length (initial : State) (i : Site) (dst src : Address) (n : Nat) :
    (copyTrace initial.pc i dst src n).length = 6 * (n / 8) + 5 * (n % 8) + 5 := by
  unfold copyTrace
  rw [List.length_cons, List.length_map, Discv5.Copy.ARM64.callTrace_length]

private theorem move_length (initial : State) (i : Nat) : (moveSlotTrace initial i).length = 96 := by
  unfold moveSlotTrace
  simp only [List.length_append, copy_length, List.length_cons, List.length_nil]
  rfl

private theorem shift_length (initial : State) (last steps : Nat) :
    (shiftTrace initial last steps).length = 98 * steps + 2 := by
  induction steps generalizing last with
  | zero => rfl
  | succ steps ih =>
    simp only [shiftTrace, List.length_append, move_length, ih]
    change 2 + 96 + (98 * steps + 2) = 98 * (steps + 1) + 2
    omega

private theorem startShift_bound (initial : State) : (startShiftTrace initial).length ≤ 3 := by
  unfold startShiftTrace
  split <;> simp

private theorem place_length (initial : State) (i : Nat) : (placeTrace initial i).length = 89 := by
  unfold placeTrace
  rw [List.length_append, copy_length]
  rfl

theorem installTrace_bound (initial : State) (i : Nat) : (installTrace initial i).length ≤ 1581 := by
  have top := shiftTop_bounded initial
  change shiftTop initial < 16 at top
  have start := startShift_bound initial
  unfold installTrace
  simp only [List.length_append, shift_length, place_length]
  change (startShiftTrace initial).length + (98 * (shiftTop initial-i) + 2) + 89 + 2 + 8 + 7 ≤ 1581
  omega

end Discv5.CandidateInsert.ARM64
