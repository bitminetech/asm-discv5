import Proofs.Discv5CandidateInsertARM64FindTrace
import Proofs.Discv5CandidateInsertARM64Bounds

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in savedBytes saved_length write_bytes_preserves_read)
open Discv5.Copy.ARM64 (writeBytes_perm)
open Discv5.ENREndpoint.ARM64 (read64_same)

theorem frame_after_spills {initial : State} (entry : Entry initial) : DataFrame initial (spilled initial) := by
  refine ⟨?_, fun _ stackOutside _ =>
    frame_write_outside entry (saved := savedBytes initial 6) (by rw [saved_length]; decide) stackOutside, ?_⟩
  · exact funext (fun p => writeBytes_perm _ _ p _)
  · exact fun a n read => write_bytes_preserves_read _ _ a _ n read

theorem active_from_lookup {initial : State} (entry : Entry initial) {m : Memory}
    (same : ∀ p, (lookupLoan initial).Contains p → m.cells p = initial.mem.cells p) :
    active (initial.setMem m) = active initial := by
  apply active_agrees
  · change (m.read64 (countAddress initial)).toNat = count initial
    apply congrArg BitVec.toNat
    apply read64_same
    intro j width
    exact same _ (table_in_lookup entry (count_contains entry ⟨j, width, rfl⟩))
  · intro i valid
    apply candidate_agreement
    apply read_bytes_eq
    intro j width
    unfold Memory.read8
    rw [same _ (slot_in_lookup entry (Nat.lt_of_lt_of_le valid entry.countLimit) width)]

def rejectionTrace (initial : State) : List Access := event initial.pc 65 :: epilogue initial

theorem execute_reject {initial s : State} (entry : Entry initial) (cursor : Cursor initial 65 s)
    (stack : s.sp = (frame initial).base) (data : DataFrame initial s.mem) (saved : SavedFrame initial s.mem)
    (reject : result initial = (false, active initial))
    (lookupSame : ∀ p, (lookupLoan initial).Contains p → s.mem.cells p = initial.mem.cells p) :
    ∃ t, Replay initial.pc (returnPC initial) s (rejectionTrace initial) t ∧
      Preserved initial t ∧ Returned initial t ∧ DataFrame initial t.mem ∧ IOFrame initial t := by
  obtain ⟨u, zero, ready, mem⟩ := reject_value entry cursor stack
  obtain ⟨t, run, abi, after, value, traceKept, oracleKept⟩ := finish_return entry ready (mem.symm ▸ data) (mem.symm ▸ saved)
  have finalMem := after.trans mem
  have kept : Returned initial t := by
    unfold Returned
    rw [reject, finalMem]
    exact ⟨value, active_from_lookup entry lookupSame, fun _ => lookupSame⟩
  exact ⟨t, zero.append run, abi, kept, finalMem.symm ▸ data, ready.cursor.io.trans ⟨traceKept, oracleKept⟩⟩

def isLocal (initial : State) : Bool := identifier initial.mem (node initial) == identifier initial.mem (localId initial)

def insertIndex (initial : State) : Nat := remainingPosition initial 0 (count initial)

theorem insertIndex_bound (initial : State) : insertIndex initial ≤ count initial := by
  unfold insertIndex
  rw [position_model, ← active_length]
  exact position_bound ..

theorem result_policy (initial : State) : result initial =
    if isLocal initial || duplicate initial || capacity ≤ insertIndex initial then (false, active initial)
    else (true, replaceAt initial (insertIndex initial)) := by
  unfold result reference isLocal duplicate replaceAt insertIndex
  rw [position_model]
  rfl

def orderTailTrace (initial : State) : List Access :=
  startOrderTrace initial ++ canonicalOrderTrace initial 0 (count initial) ++ [event initial.pc 33, event initial.pc 34] ++
    if insertIndex initial < capacity then installTrace initial (insertIndex initial) else rejectionTrace initial

def enterFindTrace (initial : State) : List Access := [event initial.pc 15, event initial.pc 16, event initial.pc 17]

def canonicalTrace (initial : State) : List Access :=
  prepareTrace initial ++ localCheckEvents initial ++
    if isLocal initial then event initial.pc 15 :: rejectionTrace initial
    else enterFindTrace initial ++ canonicalFindTrace initial ++
      if duplicate initial then event initial.pc 19 :: rejectionTrace initial else orderTailTrace initial

structure Execution (initial t : State) (trace : List Access) : Prop where
  native : Replay initial.pc (returnPC initial) initial trace t
  abi : Preserved initial t
  output : Returned initial t
  frame : DataFrame initial t.mem
  bound : trace.length ≤ retirementBudget
  shape : trace = canonicalTrace initial
  io : IOFrame initial t

private theorem execute_order {initial pre found : State} (closer : Discv5.Requirements.Closer.ARM64.Expected)
    (copy : CheckedCopy) (entry : Entry initial) (findReady : FindReady initial pre) (foundState : FindReturned initial pre found)
    (zero : found.readReg64 .x0 = 0#64) (nonlocal : isLocal initial = false) (newNode : duplicate initial = false) :
    ∃ t trace, Replay initial.pc (returnPC initial) found trace t ∧
      Preserved initial t ∧ Returned initial t ∧ DataFrame initial t.mem ∧ trace.length ≤ 2580 ∧
      trace = orderTailTrace initial ∧ IOFrame initial t := by
  obtain ⟨_, setup, ready⟩ := start_order entry foundState zero
  obtain ⟨_, scanTrace, scan, at33, scanBudget, scanShape⟩ := scan_order closer entry foundState ready (i := 0) (fuel := count initial) (by omega)
  change OrderCursor initial found 33 (insertIndex initial) _ at at33
  have bound := insertIndex_bound initial
  obtain ⟨_, gate, checked⟩ := capacity_guard entry at33 bound
  have data := frame_after_find entry findReady foundState
  have saved := saved_frame_after_find entry foundState
  have maxCount := entry.countLimit
  change count initial ≤ 16 at maxCount
  by_cases valid : insertIndex initial < capacity
  · rw [capacityNext, if_pos valid] at checked
    obtain ⟨t, run, abi, frame, one, mem, io⟩ :=
      execute_install copy entry checked valid bound data saved (count_value_after_find entry foundState)
    have result : result initial = (true, replaceAt initial (insertIndex initial)) := by
      rw [result_policy]
      simp [nonlocal, newNode, Nat.not_le_of_lt valid]
    have returned : Returned initial t := by
      unfold Returned
      rw [result, mem]
      exact ⟨one, installed_active entry valid bound data (after_find_slot entry foundState), fun impossible => by contradiction⟩
    refine ⟨t, startOrderTrace initial ++ scanTrace ++ [event initial.pc 33, event initial.pc 34] ++
      installTrace initial (insertIndex initial), ((setup.append scan).append gate).append run, abi, returned, frame, ?_, ?_, io⟩
    · have install := installTrace_bound initial (insertIndex initial)
      simp only [List.length_append]
      change 3 + scanTrace.length + 2 + (installTrace initial (insertIndex initial)).length ≤ 2580
      omega
    · rw [orderTailTrace, if_pos valid, scanShape]
  · rw [capacityNext, if_neg valid] at checked
    have policy : result initial = (false, active initial) := by
      rw [result_policy]
      simp [nonlocal, newNode, Nat.le_of_not_gt valid]
    obtain ⟨t, run, abi, returned, frame, io⟩ := execute_reject entry checked.cursor checked.frame.stack
      (checked.frame.memory.symm ▸ data) (checked.frame.memory.symm ▸ saved) policy
      (fun p inside => (congrArg (fun m : Memory => m.cells p) checked.frame.memory).trans
        (find_lookup_agrees entry foundState inside))
    refine ⟨t, startOrderTrace initial ++ scanTrace ++ [event initial.pc 33, event initial.pc 34] ++ rejectionTrace initial,
      ((setup.append scan).append gate).append run, abi, returned, frame, ?_, ?_, io⟩
    · simp only [List.length_append]
      change 3 + scanTrace.length + 2 + 8 ≤ 2580
      omega
    · rw [orderTailTrace, if_neg valid, scanShape]

private theorem local_result {initial before s : State} (entry : Entry initial) (comparison : Compared initial before s) :
    s.readReg64 .x0 ≠ 0#64 ↔ isLocal initial = true := by
  rw [compared_reference entry comparison]
  unfold isLocal
  rw [beq_iff_eq]
  by_cases same : identifier initial.mem (localId initial) = identifier initial.mem (node initial)
  · simp [same]
  · simp [same, Ne.symm same]

private theorem lookup_after_spills {initial : State} (entry : Entry initial) (p : Address)
    (lookupByte : (lookupLoan initial).Contains p) : (spilled initial).cells p = initial.mem.cells p :=
  frame_write_outside entry (saved := savedBytes initial 6) (by rw [saved_length]; decide) (entry.stackLookup _ lookupByte)

set_option maxHeartbeats 900000 in
theorem execute {initial : State} (equal : Discv5.Requirements.ByteEqual.ARM64.Expected)
    (find : CheckedFind) (closer : Discv5.Requirements.Closer.ARM64.Expected) (copy : CheckedCopy) (entry : Entry initial) :
    ∃ t trace, Execution initial t trace := by
  obtain ⟨_, prologue, prepare⟩ := prepare entry
  obtain ⟨a, compare, checked⟩ := call_local_compare equal entry prepare
  have head := prologue.append compare
  by_cases localNode : isLocal initial = true
  · let rejected := a.setPC (sitePC initial.pc 65)
    have decision : a.readReg64 .x0 ≠ 0#64 := (local_result entry checked).mpr localNode
    obtain ⟨branch, cursor⟩ := reject_local entry checked decision
    have mem : rejected.mem = spilled initial := checked.memory
    have policy : result initial = (false, active initial) := by simp [result_policy, localNode]
    obtain ⟨t, exit, abi, result, frame, io⟩ := execute_reject entry cursor checked.stack
      (mem.symm ▸ frame_after_spills entry) (mem.symm ▸ fun _ _ => rfl) policy
      (fun p inside => (congrArg (fun m : Memory => m.cells p) mem).trans (lookup_after_spills entry p inside))
    refine ⟨t, _, (head.append branch).append exit, abi, result, frame, ?_, ?_, io⟩
    · simp only [List.length_append, localCheck_length]
      change 253 ≤ 7000
      decide
    · simp [canonicalTrace, localNode, List.append_assoc]
  · have decision : a.readReg64 .x0 = 0#64 := by
      by_cases same : a.readReg64 .x0 = 0#64
      · exact same
      · exact False.elim (localNode ((local_result entry checked).mp same))
    have nonlocal := Bool.eq_false_iff.mpr localNode
    obtain ⟨u, starts, ready⟩ := prepare_find entry prepare checked decision
    obtain ⟨b, searched, found⟩ := call_find equal find entry ready
    have head := (head.append starts).append searched
    have findBudget := findTrace_bound entry ready
    have findShape := find_trace_fixed entry ready
    by_cases known : duplicate initial = true
    · let rejected := b.setPC (sitePC initial.pc 65)
      have nonzero : b.readReg64 .x0 ≠ 0#64 := (duplicate_result entry ready found).mpr known
      obtain ⟨branch, cursor⟩ := reject_duplicate entry found nonzero
      have policy : result initial = (false, active initial) := by simp [result_policy, known]
      have data := frame_after_find entry ready found
      have saved := saved_frame_after_find entry found
      obtain ⟨t, exit, abi, result, frame, io⟩ := execute_reject (s := rejected) entry cursor found.stack
        data saved policy (fun _ => find_lookup_agrees entry found)
      refine ⟨t, _, (head.append branch).append exit, abi, result, frame, ?_, ?_, io⟩
      · simp only [List.length_append, localCheck_length]
        change 14 + 230 + 3 + (findTrace initial u).length + 1 + 8 ≤ 7000
        omega
      · simp [canonicalTrace, nonlocal, known, findShape, enterFindTrace, List.append_assoc]
    · have zero : b.readReg64 .x0 = 0#64 := by
        by_cases same : b.readReg64 .x0 = 0#64
        · exact same
        · exact False.elim (known ((duplicate_result entry ready found).mp same))
      obtain ⟨t, trace, run, abi, result, frame, bound, orderShape, io⟩ := execute_order closer copy entry ready found zero nonlocal
        (Bool.eq_false_iff.mpr known)
      refine ⟨t, _, head.append run, abi, result, frame, ?_, ?_, io⟩
      · simp only [List.length_append, localCheck_length]
        change 14 + 230 + 3 + (findTrace initial u).length + trace.length ≤ 7000
        omega
      · simp [canonicalTrace, nonlocal, known, findShape, orderShape, enterFindTrace, List.append_assoc]

end Discv5.CandidateInsert.ARM64
