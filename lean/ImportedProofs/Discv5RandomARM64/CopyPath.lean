import ImportedProofs.Discv5RandomARM64.Clamp
import Equal.Discv5CopyARM64

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Reseed.ARM64 (Word linkState wrapper_steps_trans)
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem chunk_nat (count : Word) : (chunk count).toNat = min count.toNat 32 := by
  unfold chunk
  rw [BitVec.ult_eq_decide]
  by_cases small : count.toNat < 32
  · simp [small, Nat.min_eq_left (by omega : count.toNat ≤ 32)]
  · simp [small, Nat.min_eq_right (by omega : 32 ≤ count.toNat)]

def copyArgs (s : State) : State :=
  let reduced := s.writeReg64 .x21 (s.readReg64 .x21 - s.readReg64 .x2)
  let destination := reduced.writeReg64 .x0 (s.readReg64 .x20)
  (destination.writeReg64 .x1 (s.sp + 64#64)).setPC (s.pc + 12#64)

theorem copy_args_run (calls : BranchWords) (s : State) :
    runWords (copyArguments calls) s = some (copyArgs s) := by
  rw [runWords_decode]
  change some (runDecoded [.addSubShift .W64 .SUB .x21 .x21 .x2 .LSL 0,
    .logicalShift .W64 .ORR .x0 .xzr .x20 .LSL 0,
    .addSubImm .W64 .ADD .x1 .sp 64#12 false] s) = _
  simp (config := {decide := true}) [runDecoded, execInstWithSvc, execAddSubShift, execLogicalShift,
    execAddSubImm, evalAddSub, evalLogical, shiftVal, shift64,
    State.readReg, State.writeReg, State.advancePC, State.setPC, State.writeReg64,
    State.readReg64, RegFile.write, RegFile.read, copyArgs,
    addWithCarry64_add, addWithCarry64_sub, BitVec.add_assoc]

theorem copy_args_steps {base : Word} {calls : BranchWords} {s : State} (pc : s.pc = base + 116#64)
    (loaded : (program base calls).CodeLoaded s.mem) (live : s.status = .Running) :
    Steps (program base calls) s (copyArgs (selected s)) ∧
      (copyArgs (selected s)).pc = base + 140#64 := by
  obtain ⟨cmp, next⟩ := compare_select_steps pc live loaded
  obtain ⟨args, done⟩ := sequential_steps base calls (copyArguments calls) (selected s)
    (copyArgs (selected s)) 32 (copy_args_sequential calls) (show 32+3 ≤ 46 by decide)
    (segment_identity calls 32 3) next loaded (copy_args_run _ _) live
  exact ⟨wrapper_steps_trans cmp args, done⟩

def resumeLoop (base : Word) (s : State) : State :=
  (s.writeReg64 .x20 (s.readReg64 .x0)).setPC (base + 44#64)

theorem after_copy {base : Word} {calls : BranchWords} {s : State}
    (pc : s.pc = base + 144#64) (loaded : (program base calls).CodeLoaded s.mem)
    (live : s.status = .Running) : Steps (program base calls) s (resumeLoop base s) := by
  let mid := (s.writeReg64 .x20 (s.readReg64 .x0)).advancePC
  have f : (program base calls).fetch (base + 144#64) =
      some (.logicalShift .W64 .ORR .x20 .xzr .x0 .LSL 0) :=
    (word_fetch base calls ⟨36,by decide⟩).trans (show decode 0xaa0003f4#32 = _ from by decide +kernel)
  rw [← pc] at f
  have retire := Step.exec live (loaded_fetch_of_fetch loaded f)
  have executed : (program base calls).evalInst (.logicalShift .W64 .ORR .x20 .xzr .x0 .LSL 0) s = mid := by
    simp (config := {decide := true}) [mid, Program.evalInst, execInstWithSvc, execLogicalShift,
      evalLogical, shiftVal, shift64, State.readReg, State.writeReg]
  rw [executed] at retire
  have resumePC : mid.pc = base + 148#64 := by
    change s.pc + 4#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have branch := back_step resumePC live loaded
  exact .step retire (.step branch (.refl _))

end Discv5.Random.ARM64
