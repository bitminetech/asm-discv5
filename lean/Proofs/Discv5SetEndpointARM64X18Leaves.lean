import Proofs.Discv5SetEndpointARM64X18

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline
set_option maxRecDepth 7000
set_option maxHeartbeats 8000000
set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

theorem copy_inst_x18 (i : Instr) (p : Program) (s : State)
    (member : i ∈ Discv5.Copy.ARM64.instructions) :
    (p.evalInst i s).readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := by
  simp only [Discv5.Copy.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Discv5.Copy.ARM64.compare, Discv5.Copy.ARM64.branchToBytes,
      Discv5.Copy.ARM64.loadWord, Discv5.Copy.ARM64.storeWord, Discv5.Copy.ARM64.subEight,
      Discv5.Copy.ARM64.wordBack, Discv5.Copy.ARM64.branchToRet, Discv5.Copy.ARM64.loadByte,
      Discv5.Copy.ARM64.storeByte, Discv5.Copy.ARM64.subOne, Discv5.Copy.ARM64.byteBack,
      Discv5.Copy.ARM64.ret]
  all_goals simp only [Program.evalInst, execInstWithSvc, execLdr, execStr, execLdp, execStp,
      execAddSubImm, execAddSubShift, execLogicalShift, execMoveWide, execDataProc3,
      evalAddrMode, Prod.fst, Prod.snd]
  all_goals repeat' split
  all_goals simp [State.readReg64, State.writeReg, State.writeReg64, State.writeReg32,
    State.advancePC, State.setMem, State.setPC, State.setPState, State.setStatus, RegFile.read, RegFile.write]

theorem store_inst_x18 (i : Instr) (p : Program) (s : State)
    (member : i ∈ Discv5.StoreBE.ARM64.instructions) :
    (p.evalInst i s).readReg64 (.gpr 18) = s.readReg64 (.gpr 18) := by
  simp only [Discv5.StoreBE.ARM64.instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [Program.evalInst, execInstWithSvc, execStr, execAddSubImm, execBitfield,
      execDataProc2, evalAddrMode, Prod.fst, Prod.snd]
  all_goals repeat' split
  all_goals simp [State.readReg64, State.writeReg, State.writeReg64, State.writeReg32,
    State.advancePC, State.setMem, State.setPC, State.setPState, State.setStatus, RegFile.read, RegFile.write]

end Discv5.SetEndpoint.ARM64
