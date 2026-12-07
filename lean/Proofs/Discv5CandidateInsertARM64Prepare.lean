import Proofs.Discv5CandidateInsertARM64Step
import Proofs.Discv5NodeCountARM64Round
import Proofs.Discv5ENREndpointARM64Memory

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in pushed savedBytes saved_length setupTrace)
open Discv5.Copy.ARM64 (writeBytes_readable)
open Discv5.Model.NodeCount.ARM64 (writeAt write_read)

set_option maxRecDepth 5000

def spilled (s : State) : Memory := s.mem.writeBytes (frame s).base (savedBytes s 6)

theorem scratch_loan_valid {s : State} (entry : Entry s) : (scratchLoan s).Valid := by
  have extent := entry.scratchValid
  change ((scratch s) + 8#64).toNat + 8 ≤ 2^64
  rw [BitVec.toNat_add]
  change ((scratch s).toNat + 8) % 2^64 + 8 ≤ 2^64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private theorem spilled_scratch_read {s : State} (entry : Entry s) :
    (spilled s).canRead (scratch s + 8#64) 8 = true := by
  unfold spilled
  rw [writeBytes_readable]
  · exact entry.scratchRead
  · intro a read writes
    obtain ⟨i, hi, rfl⟩ := read
    obtain ⟨j, hj, atStack⟩ := writes
    have scratchByte := offset_in (scratch_loan_valid entry) hi
    have stackByte : (stack s).Contains ((frame s).base + BitVec.ofNat 64 j) := by
      apply frame_within_stack entry (offset_in (frame_valid entry) ?_)
      rw [saved_length] at hj
      exact hj
    apply (entry.writableSeparate (scratchLoan s) (by simp)).1 _ scratchByte
    exact atStack.symm ▸ stackByte

private theorem spilled_scratch_value {s : State} (entry : Entry s) :
    (spilled s).read64 (scratch s + 8#64) = statePtr s := by
  apply Discv5.ENREndpoint.ARM64.read64_same
  intro i hi
  apply frame_write_outside entry (by rw [saved_length]; decide)
  exact (entry.writableSeparate (scratchLoan s) (by simp)).1 _
    (offset_in (scratch_loan_valid entry) hi)

def prepareTrace (s : State) : List Access :=
  setupTrace s ++ [event s.pc 7, event s.pc 8, event s.pc 9,
    event s.pc 10 (some (scratch s + 8#64, 8)), event s.pc 11, event s.pc 12, event s.pc 13]

structure Prepared (initial current : State) : Prop where
  cursor : Cursor initial 14 current
  memory : current.mem = spilled initial
  stack : current.sp = (frame initial).base
  lookupReg : current.readReg64 (.gpr 19) = lookup initial
  nodeReg : current.readReg64 (.gpr 20) = node initial
  scratchReg : current.readReg64 (.gpr 28) = scratch initial
  left : current.readReg64 .x0 = localId initial
  right : current.readReg64 .x1 = node initial
  width : current.readReg64 .x2 = 32#64

structure Arguments (initial current : State) : Prop where
  cursor : Cursor initial 10 current
  memory : current.mem = spilled initial
  stack : current.sp = (frame initial).base
  lookupReg : current.readReg64 (.gpr 19) = lookup initial
  nodeReg : current.readReg64 (.gpr 20) = node initial
  scratchReg : current.readReg64 (.gpr 28) = scratch initial

set_option maxHeartbeats 500000 in
private theorem save_arguments {initial s : State} (entry : Entry initial) (cursor : Cursor initial 7 s)
    (memory : s.mem = spilled initial) (stack : s.sp = (frame initial).base)
    (scratchReg : s.readReg64 .x0 = scratch initial) (lookupReg : s.readReg64 .x1 = lookup initial)
    (nodeReg : s.readReg64 .x2 = node initial) :
    ∃ t, Replay initial.pc (returnPC initial) s [event initial.pc 7, event initial.pc 8, event initial.pc 9] t ∧
      Arguments initial t := by
  let t8 := writeAt s 28 (s.readReg64 .x0) (sitePC initial.pc 8)
  let t9 := writeAt t8 19 (t8.readReg64 .x1) (sitePC initial.pc 9)
  let t10 := writeAt t9 20 (t9.readReg64 .x2) (sitePC initial.pc 10)
  have move7 := cursor.move (j := 8) entry 28 0 (by decide) rfl rfl
  have cursor8 : Cursor initial 8 t8 := move7.2
  have move8 := cursor8.move (j := 9) entry 19 1 (by decide) rfl rfl
  have cursor9 : Cursor initial 9 t9 := move8.2
  have move9 := cursor9.move (j := 10) entry 20 2 (by decide) rfl rfl
  refine ⟨t10, move7.1.append (move8.1.append move9.1), ⟨move9.2, ?_, ?_, ?_, ?_, ?_⟩⟩
  · simpa [t10, t9, t8, Discv5.Model.NodeCount.ARM64.write_mem] using memory
  · exact stack
  · simpa [t10, t9, t8, write_read] using lookupReg
  · simpa [t10, t9, t8, write_read] using nodeReg
  · simpa [t10, t9, t8, write_read] using scratchReg

set_option maxHeartbeats 500000 in
private theorem prepare_comparison {initial s : State} (entry : Entry initial) (args : Arguments initial s) :
    ∃ t, Replay initial.pc (returnPC initial) s
      [event initial.pc 10 (some (scratch initial + 8#64, 8)), event initial.pc 11,
        event initial.pc 12, event initial.pc 13] t ∧ Prepared initial t := by
  have permission : s.mem.canRead (s.readReg64 (.gpr 28) + 8#64) 8 = true := by
    rw [args.scratchReg, args.memory]
    exact spilled_scratch_read entry
  have scratchValue : s.mem.read64 (s.readReg64 (.gpr 28) + 8#64) = statePtr initial := by
    rw [args.scratchReg, args.memory]
    exact spilled_scratch_value entry
  let t11 := writeAt s 9 (s.mem.read64 (s.readReg64 (.gpr 28) + 8#64)) (sitePC initial.pc 11)
  let t12 := writeAt t11 0 (t11.readReg64 (.gpr 9) + 72#64) (sitePC initial.pc 12)
  let t13 := writeAt t12 1 (t12.readReg64 (.gpr 20)) (sitePC initial.pc 13)
  let t14 := writeAt t13 2 32 (sitePC initial.pc 14)
  have load := args.cursor.load64 (j := 11) entry 9 28 8 (by decide) rfl rfl permission
  have cursor11 : Cursor initial 11 t11 := load.2
  have add := cursor11.add (j := 12) entry 0 9 72 (by decide) rfl rfl
  have cursor12 : Cursor initial 12 t12 := add.2
  have move12 := cursor12.move (j := 13) entry 1 20 (by decide) rfl rfl
  have cursor13 : Cursor initial 13 t13 := move12.2
  have width := cursor13.constant (j := 14) entry 2 32 (by decide) rfl rfl
  have cleanLoad : Replay initial.pc (returnPC initial) s
      [event initial.pc 10 (some (scratch initial + 8#64, 8))] t11 := by
    have sameEvent : event initial.pc 10 (some (s.readReg64 (.gpr 28) + 8#64, 8)) =
        event initial.pc 10 (some (scratch initial + 8#64, 8)) := by rw [args.scratchReg]
    rw [← sameEvent]
    exact load.1
  refine ⟨t14, cleanLoad.append (add.1.append (move12.1.append width.1)), ?_⟩
  refine ⟨width.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [t14, t13, t12, t11, Discv5.Model.NodeCount.ARM64.write_mem] using args.memory
  · exact args.stack
  · simpa [t14, t13, t12, t11, write_read] using args.lookupReg
  · simpa [t14, t13, t12, t11, write_read] using args.nodeReg
  · simpa [t14, t13, t12, t11, write_read] using args.scratchReg
  · simp [t14, t13, t12, t11, write_read, localId]
    exact scratchValue
  · simpa [t14, t13, t12, t11, write_read] using args.nodeReg
  · simp [t14, write_read]

theorem prepare {s : State} (entry : Entry s) :
    ∃ t, Replay s.pc (returnPC s) s (prepareTrace s) t ∧ Prepared s t := by
  let t7 := pushed s 6
  have mem7 : t7.mem = spilled s := by
    simp only [t7, pushed, State.setPC, State.writeReg64, State.setMem, spilled,
      Discv5.Bucket.ARM64.stack, frame]
  have cursor : Cursor s 7 t7 := by
    refine ⟨?_, rfl, entry.live, ⟨rfl, rfl⟩⟩
    rw [mem7]
    exact caller_image_after_spills entry (saved := savedBytes s 6) (by rw [saved_length]; decide)
  obtain ⟨t10, argsReplay, args⟩ := save_arguments entry cursor mem7 rfl rfl rfl rfl
  obtain ⟨t14, comparisonReplay, ready⟩ := prepare_comparison entry args
  exact ⟨t14, (setup entry).append (argsReplay.append comparisonReplay), ready⟩

end Discv5.CandidateInsert.ARM64
