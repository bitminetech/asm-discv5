import Proofs.Discv5CandidateInsertARM64Result

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.NodeCount.ARM64 (write_other)
open Discv5.Bucket.ARM64 (offset_in savedBytes saved_length)
open Discv5.Copy.ARM64 (readBytes)

def duplicate (initial : State) : Bool := alreadyKnown (readNode initial.mem (node initial)) (active initial)

theorem find_lookup_agrees {initial s t : State} (entry : Entry initial) (found : FindReturned initial s t)
    {p : Address} (inside : (lookupLoan initial).Contains p) : t.mem.cells p = initial.mem.cells p :=
  cells_after_find entry found (entry.stackLookup _ inside)

theorem count_value_after_find {initial s t : State} (entry : Entry initial) (found : FindReturned initial s t) :
    t.mem.read64 (countAddress initial) = initial.mem.read64 (countAddress initial) := by
  rw [(count_after_find entry found).2, count, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem after_find_slot {initial s t : State} (entry : Entry initial) (found : FindReturned initial s t)
    (index : Nat) (activeIndex : index < count initial) : loadCandidate t.mem (slot initial index) = readSlot initial index := by
  have valid : index < capacity := Nat.lt_of_lt_of_le activeIndex entry.countLimit
  apply candidate_agreement
  apply read_bytes_eq
  intro j width
  unfold Memory.read8
  rw [find_lookup_agrees entry found (slot_in_lookup entry valid width)]

theorem active_after_find {initial s t : State} (entry : Entry initial) (found : FindReturned initial s t) :
    active (initial.setMem t.mem) = active initial := by
  apply active_agrees
  · change (t.mem.read64 (countAddress initial)).toNat = count initial
    rw [count_value_after_find entry found]
    rfl
  · exact after_find_slot entry found

private theorem native_match {initial s : State} (entry : Entry initial) (ready : FindReady initial s)
    (i : Nat) (valid : i < capacity) :
    Discv5.Reference.CandidateFind.idMatches (Discv5.CandidateFind.ARM64.request (findEnter initial s))
      (Discv5.CandidateFind.ARM64.slotData (findEnter initial s)) i =
      ((readSlot initial i).peer.id == (readNode initial.mem (node initial)).id) := by
  let entered := findEnter initial s
  have lookupArg : Discv5.CandidateFind.ARM64.lookup entered = lookup initial :=
    (write_other s 30 0 _ _ (by decide)).trans ready.left
  have nodeArg : Discv5.CandidateFind.ARM64.needle entered = node initial :=
    (write_other s 30 1 _ _ (by decide)).trans ready.right
  have memory : entered.mem = spilled initial := ready.memory
  unfold Discv5.Reference.CandidateFind.idMatches Discv5.CandidateFind.ARM64.request Discv5.CandidateFind.ARM64.slotData
  change (Discv5.Reference.byteEqual
      (fun j => entered.mem.read8 (Discv5.Reference.CandidateFind.slotAddress
        (Discv5.CandidateFind.ARM64.lookup entered) i + BitVec.ofNat 64 j))
      (fun j => entered.mem.read8 (Discv5.CandidateFind.ARM64.needle entered + BitVec.ofNat 64 j)) 32 == 1#64) = _
  rw [lookupArg, nodeArg, memory, equal_reference]
  have slotId : identifier (spilled initial) (slot initial i) = identifier initial.mem (slot initial i) := by
    apply identifier_eq_of_bytes
    intro j width
    have p : (lookupLoan initial).Contains (slot initial i + BitVec.ofNat 64 j) :=
      slot_in_lookup entry valid (by omega)
    unfold Memory.read8
    have same : (spilled initial).cells (slot initial i + BitVec.ofNat 64 j) =
        initial.mem.cells (slot initial i + BitVec.ofNat 64 j) :=
      frame_write_outside entry (saved := savedBytes initial 6) (by rw [saved_length]; decide) (entry.stackLookup _ p)
    rw [same]
  have nodeId : identifier (spilled initial) (node initial) = identifier initial.mem (node initial) := by
    apply identifier_eq_of_bytes
    intro j width
    have p : (nodeLoan initial).Contains (node initial + BitVec.ofNat 64 j) :=
      offset_in entry.nodeValid (by change j < 104; omega)
    unfold Memory.read8
    have same : (spilled initial).cells (node initial + BitVec.ofNat 64 j) =
        initial.mem.cells (node initial + BitVec.ofNat 64 j) :=
      frame_write_outside entry (saved := savedBytes initial 6) (by rw [saved_length]; decide)
        ((entry.writableSeparate _ (by simp)).1 _ p)
    rw [same]
  change ((if identifier (spilled initial) (slot initial i) = identifier (spilled initial) (node initial)
    then 1#64 else 0#64) == 1#64) = (identifier initial.mem (slot initial i) == identifier initial.mem (node initial))
  rw [slotId, nodeId]
  by_cases same : identifier initial.mem (slot initial i) = identifier initial.mem (node initial)
  · simp [same]
  · simp [same]

theorem duplicate_result {initial s t : State} (entry : Entry initial)
    (ready : FindReady initial s) (found : FindReturned initial s t) :
    (t.readReg64 .x0 ≠ 0#64) ↔ duplicate initial = true := by
  let entered := findEnter initial s
  have lookupArg : Discv5.CandidateFind.ARM64.lookup entered = lookup initial :=
    (write_other s 30 0 _ _ (by decide)).trans ready.left
  have memory : entered.mem = spilled initial := ready.memory
  have countArg : Discv5.CandidateFind.ARM64.count entered = count initial := by
    unfold Discv5.CandidateFind.ARM64.count Discv5.CandidateFind.ARM64.countAddress
    rw [lookupArg, memory]
    change ((spilled initial).read64 (countAddress initial)).toNat = _
    rw [after_spills_count entry]
    rfl
  let matchId := Discv5.Reference.CandidateFind.idMatches (Discv5.CandidateFind.ARM64.request entered)
    (Discv5.CandidateFind.ARM64.slotData entered)
  let first := (List.range (count initial)).find? matchId
  have foundSlot : t.readReg64 .x0 = (first.map (slot initial)).getD 0 := by
    have actual := found.value
    unfold Discv5.CandidateFind.ARM64.Returned Discv5.Reference.CandidateFind.result Discv5.Reference.CandidateFind.find at actual
    change t.readReg64 .x0 = (((List.range (Discv5.CandidateFind.ARM64.count entered)).find? matchId).map
      (Discv5.Reference.CandidateFind.slotAddress (Discv5.CandidateFind.ARM64.lookup entered))).getD 0 at actual
    rwa [lookupArg, countArg] at actual
  have listed : first.isSome = true ↔ duplicate initial = true := by
    unfold first duplicate alreadyKnown active
    rw [List.isSome_find?, List.any_map, List.any_eq_true, List.any_eq_true]
    constructor <;> rintro ⟨i, mem, same⟩
    · refine ⟨i, mem, ?_⟩
      rw [List.mem_range] at mem
      exact (native_match entry ready i (Nat.lt_of_lt_of_le mem entry.countLimit)).symm.trans same
    · refine ⟨i, mem, ?_⟩
      rw [List.mem_range] at mem
      exact (native_match entry ready i (Nat.lt_of_lt_of_le mem entry.countLimit)).trans same
  rw [← listed, foundSlot]
  cases result : first with
  | none => simp
  | some index =>
    have inRange : index < count initial := List.mem_range.mp (List.mem_of_find?_eq_some result)
    have positive : slot initial index ≠ 0#64 := by
      intro zero
      have atSlot := slot_address_nat entry (Nat.lt_of_lt_of_le inRange entry.countLimit)
      rw [zero] at atSlot
      change 0 = (lookup initial).toNat + (56 + 112*index) at atSlot
      omega
    simpa using positive

end Discv5.CandidateInsert.ARM64
