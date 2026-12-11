import ImportedProofs.Discv5RandomARM64.LocalTrace

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Reseed.ARM64 (Word releaseState restored returned)

set_option maxRecDepth 16384
set_option maxHeartbeats 2200000

theorem copy_args_trace {base : Word} {calls : BranchWords} {s : State}
    (pc : s.pc = base + 116#64) (live : s.status = .Running)
    (loaded : (program base calls).CodeLoaded s.mem) :
    ∃ events, Trace (program base calls) s events (copyArgs (selected s)) ∧
      (copyArgs (selected s)).pc = base + 140#64 := by
  obtain ⟨_,cmp,cmpPC⟩ := linear_stage base calls (compareCount calls) s (compared s) 29
    (compare_sequential calls) (show 29 + 2 ≤ 46 by decide) (segment_identity calls 29 2)
    pc loaded (compare_runs _ _) live
  have f : (program base calls).fetch (compared s).pc = some selectInstruction := by
    rw [cmpPC]
    exact (word_fetch base calls ⟨31,by decide⟩).trans (show decode 0x9a8232a2#32 = _ from by decide +kernel)
  have csel : Trace (program base calls) (compared s) [instructionObservation selectInstruction (compared s)]
      (selected s) := by
    apply Trace.step (.inr rfl) (show (compared s).status = .Running from live)
      (loaded_fetch_of_fetch (show (program base calls).CodeLoaded (compared s).mem from loaded) f)
    rw [select_runs]
    exact .nil _ live
  have actual : (selected s).pc = base + 128#64 := (compare_select_steps pc live loaded).2
  obtain ⟨_,args,callPC⟩ := linear_stage base calls (copyArguments calls) (selected s) (copyArgs (selected s))
    32 (copy_args_sequential calls) (show 32+3 ≤ 46 by decide) (segment_identity calls 32 3)
    actual loaded (copy_args_run _ _) live
  exact ⟨_,cmp.append (csel.append args),callPC⟩

theorem after_copy_trace {base : Word} {calls : BranchWords} {s : State}
    (pc : s.pc = base + 144#64) (loaded : (program base calls).CodeLoaded s.mem)
    (live : s.status = .Running) : ∃ events, Trace (program base calls) s events (resumeLoop base s) := by
  let move : Instr := .logicalShift .W64 .ORR .x20 .xzr .x0 .LSL 0
  let mid := (s.writeReg64 .x20 (s.readReg64 .x0)).advancePC
  have f : (program base calls).fetch s.pc = some move := by
    rw [pc]
    exact (word_fetch base calls ⟨36,by decide⟩).trans (show decode 0xaa0003f4#32 = _ from by decide +kernel)
  have effect : execInstWithSvc noSyscalls move s = mid := by
    simp (config := {decide := true}) [move,mid,execInstWithSvc,execLogicalShift,evalLogical,
      shiftVal,shift64,State.readReg,State.writeReg]
  have resumePC : mid.pc = base + 148#64 := by
    change s.pc + 4#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have branch := back_step resumePC live loaded
  have source : (program base calls).fetch mid.pc = some (.b (-104#64)) := by
    rw [resumePC]
    exact back_fetch base calls
  have tail := of_one_step (.inl (.inl rfl)) source
    (show (program base calls).CodeLoaded mid.mem from loaded)
    (show mid.status = .Running from live) (show (resumeLoop base s).status = .Running from live)
    (show Step (program base calls) mid (resumeLoop base s) from branch)
  exact ⟨_,.step (.inl (.inl rfl)) live (loaded_fetch_of_fetch loaded f) (effect.symm ▸ tail)⟩

theorem exit_trace {base : Word} {calls : BranchWords} {s : State}
    (pc : s.pc = base + 152#64) (running : s.status = .Running)
    (loaded : (program base calls).CodeLoaded s.mem)
    (aligned : (releaseState s).spAligned = true)
    (canRead : ∀ i : Fin 12, s.mem.canRead ((releaseState s).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    ∃ events, Trace (program base calls) s events (returned s) := by
  obtain ⟨_,path,addr⟩ := linear_stage base calls (restore calls) s (restored s) 38
    (restore_sequential calls) (show 38+7 ≤ 46 by decide) (segment_identity calls 38 7)
    pc loaded (restore_runs _ _ aligned canRead) running
  have f : (program base calls).fetch (restored s).pc = some (.ret .x30) := by
    rw [addr]
    exact (word_fetch base calls ⟨45,by decide⟩).trans (show decode 0xd65f03c0#32 = _ from by decide +kernel)
  have tail : Trace (program base calls) (restored s) [instructionObservation (.ret .x30) (restored s)]
      (returned s) := .step (.inl (.inl rfl)) running (loaded_fetch_of_fetch loaded f) (.nil _ running)
  exact ⟨_,path.append tail⟩

theorem final_trace {base sha copy : Word} {calls : BranchWords} {s out : State}
    (entry : Entry base sha copy calls s) (result : LoopEffect base (loopStart s) out) :
    ∃ events, Trace (program base calls) out events (returned out) := by
  apply exit_trace result.pc result.live (return_image_loaded entry result)
  · apply beq_iff_eq.mpr
    change (releaseState out).sp &&& 15#64 = 0#64
    rw [release_address result]
    apply Discv5.Reseed.ARM64.sp_mask_of_mod (s.writeReg64 .sp (s.sp - 96#64))
    change (s.sp - 96#64).toNat % 16 = 0
    have reserve := entry.reserve
    have aligned := entry.aligned
    rw [Discv5.Reseed.ARM64.stack_address s 96 (by omega)]
    omega
  · exact read_for_release entry result

end Discv5.Random.ARM64
