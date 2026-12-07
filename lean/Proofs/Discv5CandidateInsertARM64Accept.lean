import Proofs.Discv5CandidateInsertARM64Restore

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (wordBytes write64_bytes)
open Discv5.Copy.ARM64 (readBytes readBytes_length writeBytes_outside)
open Discv5.ENREndpoint.ARM64 (read64_same)
open Discv5.Zero.ARM64 (Within)

def shiftTop (initial : State) : Nat := min (count initial) 15

def movedMemory (initial : State) (candidateIndex : Nat) (m : Memory) : Memory :=
  shiftTail initial (shiftTop initial) (shiftTop initial - candidateIndex) m

def withPeer (initial : State) (candidateIndex : Nat) (m : Memory) : Memory :=
  m.writeBytes (slot initial candidateIndex) (readBytes m (node initial) 104)

def installed (initial : State) (candidateIndex : Nat) (m : Memory) : Memory :=
  let moved := movedMemory initial candidateIndex m
  let copied := withPeer initial candidateIndex moved
  let cleared := copied.write64 (slot initial candidateIndex + 104#64) 0
  cleared.write64 (countAddress initial) (nextCount initial)

theorem shiftTop_bounded (initial : State) : shiftTop initial < capacity := by
  change min (count initial) 15 < 16
  have top := Nat.min_le_right (count initial) 15
  omega

private theorem count_before_update {initial : State} (entry : Entry initial) (index : Nat)
    (bound : index < capacity) (m : Memory) :
    ((withPeer initial index (movedMemory initial index m)).write64 (slot initial index + 104#64) 0).read64
      (countAddress initial) = m.read64 (countAddress initial) := by
  apply read64_same
  intro j hj
  let p := countAddress initial + BitVec.ofNat 64 j
  have countByte : Within (countAddress initial) 8 p := ⟨j, hj, rfl⟩
  have outside (i : Nat) (valid : i < capacity) : ¬Within (slot initial i) 112 p :=
    count_slot_separate entry valid countByte
  rw [write64_bytes, writeBytes_outside]
  · rw [withPeer, writeBytes_outside]
    · exact shiftTail_outside_slots (shiftTop initial) _ (shiftTop_bounded initial) m outside
    · rw [readBytes_length]
      exact fun hit => outside index bound (Discv5.Zero.ARM64.Within.prefix hit (by decide))
  · rw [word_bytes_length]
    exact fun hit => outside index bound (status_in_slot initial index hit)

def installTrace (initial : State) (index : Nat) : List Access :=
  startShiftTrace initial ++ shiftTrace initial (shiftTop initial) (shiftTop initial-index) ++
    placeTrace initial index ++ clearTrace initial index ++ countUpdateTrace initial ++ epilogue initial

theorem execute_install {initial before s : State} {index : Nat} (copy : CheckedCopy) (entry : Entry initial)
    (ready : OrderCursor initial before 35 index s) (bound : index < capacity) (countBound : index ≤ count initial)
    (data : DataFrame initial before.mem) (saved : SavedFrame initial before.mem)
    (sameCount : before.mem.read64 (countAddress initial) = initial.mem.read64 (countAddress initial)) :
    ∃ t, Replay initial.pc (returnPC initial) s (installTrace initial index) t ∧
      Preserved initial t ∧ DataFrame initial t.mem ∧ t.readReg64 .x0 = 1 ∧
      t.mem = installed initial index before.mem ∧ IOFrame initial t := by
  have top : shiftTop initial < capacity := shiftTop_bounded initial
  have last : index + (shiftTop initial - index) = shiftTop initial := by
    have numeric : index < 16 := bound
    unfold shiftTop
    exact Nat.add_sub_of_le (Nat.le_min.mpr ⟨countBound, by omega⟩)
  obtain ⟨a, clamp, start⟩ := start_shift entry ready
  change ShiftStart initial before index (shiftTop initial) a at start
  have shiftStart := start
  rw [← last] at shiftStart
  have limit : index + (shiftTop initial - index) < capacity := by rwa [last]
  obtain ⟨b, move, place, moved⟩ := shift_loop copy entry index (shiftTop initial-index) bound limit
    shiftStart (start.memory.symm ▸ data)
  rw [last] at move moved
  have bMem : b.mem = movedMemory initial index before.mem := by rwa [start.memory] at moved
  have bFrame : DataFrame initial b.mem := by
    rw [bMem]
    exact shiftTail_frame entry data _ _ top
  have bSaved : SavedFrame initial b.mem := by
    rw [bMem]
    exact saved.after_shift entry _ _ top
  obtain ⟨c, put, placed, cMem⟩ := place_node copy entry place bFrame bound
  have cSaved : SavedFrame initial c.mem := by
    rw [cMem]
    apply bSaved.write entry
    intro p hit
    rw [readBytes_length] at hit
    exact slot_contains entry bound (by decide) hit
  obtain ⟨d, zero, cleared, dMem⟩ := clear_status entry placed bound
  have dSaved : SavedFrame initial d.mem := by
    rw [dMem, write64_bytes]
    apply cSaved.write entry
    intro p hit
    rw [word_bytes_length] at hit
    exact slot_contains entry bound (by decide) (status_in_slot initial index hit)
  have dCount : d.mem.read64 (countAddress initial) = initial.mem.read64 (countAddress initial) := by
    rw [dMem, cMem, bMem]
    exact (count_before_update entry index bound before.mem).trans sameCount
  obtain ⟨e, saveCount, returning, eFrame, eMem⟩ := update_count entry cleared dCount
  have eSaved : SavedFrame initial e.mem := by
    rw [eMem, write64_bytes]
    apply dSaved.write entry
    intro p hit
    rw [word_bytes_length] at hit
    exact count_contains entry hit
  obtain ⟨t, returned, abi, memory, result, traceKept, oracleKept⟩ := finish_return entry returning eFrame eSaved
  refine ⟨t, ?_, abi, memory.symm ▸ eFrame, result, ?_, returning.cursor.io.trans ⟨traceKept, oracleKept⟩⟩
  · exact (((((clamp.append move).append put).append zero).append saveCount).append returned)
  · rw [memory, eMem, dMem, cMem, bMem]
    rfl

end Discv5.CandidateInsert.ARM64
