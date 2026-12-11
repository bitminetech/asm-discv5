import ImportedProofs.Discv5RandomARM64.Return

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Reseed.ARM64 (Word wrapper_steps_trans returned restored_nonvolatile restored_sp restored_pc)

set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

structure Functional (s out : State) : Prop where
  counter : out.mem.read64 (callerCounterRegion s).base =
    Reference.finalCounter (s.mem.read64 (callerCounterRegion s).base) (callerOutputRegion s).bytes
  bytes : ∀ i < (callerOutputRegion s).bytes,
    out.mem.read8 ((callerOutputRegion s).base + BitVec.ofNat 64 i) =
      (Reference.outputByte (initialKey s) (s.mem.read64 (callerCounterRegion s).base) i).toBitVec

structure Serial (base sha copy : Word) (calls : BranchWords) (s out : State) (fpcr : BitVec 32) : Prop where
  loop : ∃ mid, LoopRun base sha copy calls fpcr (loopStart s) mid ∧ out = returned mid
  actual : Steps (program base calls) s out
  returnedTo : out.pc = s.readReg64 .lr
  ready : out.status = .Running
  abi : ModeledCPUABI s out
  functional : Functional s out
  frame : ∀ p, ¬ (callerStackRegion s).Contains p → ¬ (callerCounterRegion s).Contains p →
    ¬ (callerOutputRegion s).Contains p → out.mem.cells p = s.mem.cells p
  platform : GlobalTail out = GlobalTail s

theorem returned_stable (s : State) : returnStable (returned s) = returnStable s := rfl

theorem loopStart_stable (s : State) : returnStable (loopStart s) = returnStable s := rfl

theorem return_serial {base sha copy : Word} {calls : BranchWords} {s : State} (fpcr : BitVec 32)
    (entry : Entry base sha copy calls s) : ∃ out, Serial base sha copy calls s out fpcr := by
  obtain ⟨prefixPath,pc⟩ := initial_steps entry
  obtain ⟨mid,loop,result⟩ := finish_loop fpcr entry.relocated _ (loop_entry_authority entry) pc
  have regs := loop_entry_registers s
  have saved := saved_for_release entry result
  have savedLR := saved (1 : Fin 12)
  have returnAddress : (returned mid).pc = s.readReg64 .lr := (restored_pc mid).trans savedLR
  have sp : (returned mid).sp = s.sp := by
    rw [restored_sp,result.stack,regs.stack]
    bv_decide
  have x18 : mid.readReg64 .x18 = s.readReg64 .x18 := by
    have h : (loopStart s).readReg64 .x18 = s.readReg64 .x18 := by
      simp (config := {decide := true}) [loopStart,moveArguments,Discv5.Reseed.ARM64.beforeBody,
        Discv5.Reseed.ARM64.enteredState,Reg.x18,Reg.x19,Reg.x20,Reg.x21,Reg.x29]
    exact result.x18.trans h
  have aligned := (returned_stable mid).trans (result.stable.trans (loopStart_stable s))
  have mode := modeled_cpu_abi s (returned mid) aligned (restored_nonvolatile mid s x18 saved) sp
  have cntPtr : counterAddress (loopStart s) = (callerCounterRegion s).base := by
    simp only [counterAddress,regs.root,callerCounterRegion]
  have outPtr : (output (loopStart s)).base = (callerOutputRegion s).base := regs.destination
  have reach : remaining (loopStart s) = (callerOutputRegion s).bytes :=
    congrArg BitVec.toNat regs.length
  refine ⟨returned mid,
    { loop := ⟨mid,loop,rfl⟩
      actual := wrapper_steps_trans prefixPath (wrapper_steps_trans loop.steps (final_steps entry result))
      returnedTo := returnAddress
      ready := result.live
      abi := mode
      functional := ⟨?_,?_⟩
      frame := fun p n1 n2 n3 => @outside_loop_start base sha copy calls s mid entry result p n1 n2 n3
      platform := ?_ }⟩
  · have h := result.counter
    rw [start_counter entry,cntPtr,reach] at h
    exact h
  · intro i hi
    have h := result.outputBytes i (reach.symm ▸ hi)
    rw [start_key entry,start_counter entry,outPtr] at h
    exact h
  · have eq := congrArg GlobalTail aligned
    exact eq

end Discv5.Random.ARM64
