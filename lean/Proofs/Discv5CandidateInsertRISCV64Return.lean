import Proofs.Discv5CandidateInsertRISCV64Restore
import Proofs.Discv5BucketRISCV64Adjust

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.CandidateFind.RISCV64 (executeScalar)
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement savedGpr saved_put add_immediate advance advanceData put_replace)

theorem advance_frame {p : Placement} {s t : Machine} (frame : Frame p s t) (next : Address) :
    Frame p s (advance t next) := (frame.put .nextPC next rfl).put .PC next rfl

theorem advance_data_frame {p : Placement} {s t : Machine} (frame : Frame p s t)
    (next : Address) (dst : Register) (value : RegisterType dst) (writable : writableRegister dst = true) :
    Frame p s (advanceData t next dst value) := (((frame.put .nextPC next rfl).put dst value writable).put .PC next rfl)


private theorem deallocate {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (atPC : s.regs.get? .PC = some (base + 230#64)) (sp : s.regs.get? .x2 = some (callerStack initial).base) :
    Replay base (link initial) s [observation s base 86]
      (advanceData s (base + 232#64) .x2 (stackPointer initial)) := by
  let next := put s .nextPC (base + 232#64)
  have read : (rX_bits (.Regidx 2)).run next = .ok (callerStack initial).base next := by
    have sr : next.regs.get? .x2 = some (callerStack initial).base := (read_put_other _ _ _ _ (by decide)).trans sp
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read next .x2 _ sr]
  have total : (callerStack initial).base + 112#64 = stackPointer initial := by
    change stackPointer initial - 112#64 + 112#64 = stackPointer initial
    exact BitVec.sub_add_cancel _ _
  have updated : (wX_bits (.Regidx 2) ((callerStack initial).base + (112 : BitVec 12).signExtend 64)).run next =
      .ok () (put next .x2 (stackPointer initial)) := by
    erw [show (112 : BitVec 12).signExtend 64 = 112#64 from rfl, total]
    rfl
  have effect : (executeScalar (siteAt 86).scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 (siteAt 86).offset + BitVec.ofNat 64 (siteAt 86).encoding.width)) =
      .ok (.Retire_Success ()) (put next .x2 (stackPointer initial)) := by
    change (executeScalar (.ITYPE (112, .Regidx 2, .Regidx 2, .ADDI))).run (put s .nextPC (base + 230#64 + 2#64)) = _
    have fall : base + 230#64 + 2#64 = base + 232#64 := by rw [BitVec.add_assoc]; rfl
    rw [fall]
    exact add_immediate 112 (.Regidx 2) (.Regidx 2) (callerStack initial).base read updated
  exact retire_at entry frame 86 atPC effect
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

private theorem return_link {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (atPC : s.regs.get? .PC = some (base + 232#64)) (ra : s.regs.get? .x1 = some (link initial)) :
    Replay base (link initial) s [observation s base 87] (advance s (link initial)) := by
  let next := put s .nextPC (base + 234#64)
  have nextFrame := frame.put .nextPC (base + 234#64) rfl
  obtain ⟨compressed, noLandingPad, _⟩ := entry.platform.profile next nextFrame.stable.1
  have aligned := halfword_aligned_of_toNat _ entry.linkAligned
  have native := run_link_return next (link initial) (base + 234#64)
    ((read_put_other _ _ _ _ (by decide)).trans ra) (read_put _ _ _) aligned compressed noLandingPad
  have effect : (executeScalar (siteAt 87).scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 (siteAt 87).offset + BitVec.ofNat 64 (siteAt 87).encoding.width)) =
      .ok (.Retire_Success ()) (put s .nextPC (link initial)) := by
    change (execute_JALR 0 (.Regidx 1) (.Regidx 0)).run (put s .nextPC (base + 232#64 + 2#64)) = _
    have fall : base + 232#64 + 2#64 = base + 234#64 := by rw [BitVec.add_assoc]; rfl
    rw [fall]
    simpa only [next, put_replace] using native
  exact retire_at entry frame 87 atPC effect (read_put _ _ _)

theorem exit_candidate_insert {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (pc : s.regs.get? .PC = some (base + 204#64)) (sp : s.regs.get? .x2 = some (callerStack initial).base)
    (mem : SpillIntact p initial s) :
    ∃ trace t, Replay base (link initial) s trace t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (link initial) ∧ t.regs.get? .x10 = s.regs.get? .x10 ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr initial i) ∧ t.mem = s.mem := by
  let spill := restored initial s base 13
  let popped := advanceData spill (base + 232#64) .x2 (stackPointer initial)
  let final := advance popped (link initial)
  obtain ⟨trace, native⟩ := restore_path entry frame pc sp mem 13 (by decide)
  have frameRestored : Frame p initial spill := restored_frame frame 13
  have stackRestored : spill.regs.get? .x2 = some (callerStack initial).base :=
    (restored_keep initial s base 13 .x2 (.inl rfl)).trans sp
  have release := deallocate entry frameRestored (restored_pc pc 13) stackRestored
  have framePopped : Frame p initial popped := advance_data_frame frameRestored _ .x2 _ rfl
  have saved (i : Nat) (fit : i < 13) : savedGpr popped i = savedGpr initial i := by
    unfold popped advanceData
    rw [saved_put .PC _ _ (.inl rfl), saved_put .x2 _ _ (.inr (.inr rfl)),
      saved_put .nextPC _ _ (.inr (.inl rfl))]
    exact restored_saved entry 13 i (by decide) fit
  have ra : popped.regs.get? .x1 = some (link initial) := (saved 0 (by decide)).trans entry.linkReg
  have last := return_link entry framePopped (read_put _ _ _) ra
  refine ⟨(trace ++ [observation spill base 86]) ++ [observation popped base 87], final, ?_, advance_frame framePopped _, read_put _ _ _, ?_, ?_, ?_, restored_mem initial s base 13⟩
  · exact (native.append release).append last
  · unfold final popped advance advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact restored_keep initial s base 13 .x10 (.inr rfl)
  · unfold final popped advance advanceData
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide), read_put, entry.stackReg]
  · intro i fit
    unfold final advance
    rw [saved_put .PC _ _ (.inl rfl), saved_put .nextPC _ _ (.inr (.inl rfl))]
    exact saved i fit


theorem exit_candidate_insert_count {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (pc : s.regs.get? .PC = some (base + 204#64)) (sp : s.regs.get? .x2 = some (callerStack initial).base)
    (mem : SpillIntact p initial s) :
    ∃ trace t, Replay base (link initial) s trace t ∧ Frame p initial t ∧
      t.regs.get? .PC = some (link initial) ∧ t.regs.get? .x10 = s.regs.get? .x10 ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr initial i) ∧ t.mem = s.mem ∧ trace.length = 15 := by
  let spill := restored initial s base 13
  let popped := advanceData spill (base + 232#64) .x2 (stackPointer initial)
  let final := advance popped (link initial)
  obtain ⟨trace, native, traceLength⟩ := restore_path_count entry frame pc sp mem 13 (by decide)
  have frameRestored : Frame p initial spill := restored_frame frame 13
  have stackRestored : spill.regs.get? .x2 = some (callerStack initial).base :=
    (restored_keep initial s base 13 .x2 (.inl rfl)).trans sp
  have release := deallocate entry frameRestored (restored_pc pc 13) stackRestored
  have framePopped : Frame p initial popped := advance_data_frame frameRestored _ .x2 _ rfl
  have saved (i : Nat) (fit : i < 13) : savedGpr popped i = savedGpr initial i := by
    unfold popped advanceData
    rw [saved_put .PC _ _ (.inl rfl), saved_put .x2 _ _ (.inr (.inr rfl)),
      saved_put .nextPC _ _ (.inr (.inl rfl))]
    exact restored_saved entry 13 i (by decide) fit
  have ra : popped.regs.get? .x1 = some (link initial) := (saved 0 (by decide)).trans entry.linkReg
  have last := return_link entry framePopped (read_put _ _ _) ra
  refine ⟨(trace ++ [observation spill base 86]) ++ [observation popped base 87], final, ?_, advance_frame framePopped _, read_put _ _ _, ?_, ?_, ?_, restored_mem initial s base 13, ?_⟩
  · exact (native.append release).append last
  · unfold final popped advance advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact restored_keep initial s base 13 .x10 (.inr rfl)
  · unfold final popped advance advanceData
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide), read_put, entry.stackReg]
  · intro i fit
    unfold final advance
    rw [saved_put .PC _ _ (.inl rfl), saved_put .nextPC _ _ (.inr (.inl rfl))]
    exact saved i fit

  · simp [List.length_append, traceLength]

end Discv5.CandidateInsert.RISCV64
