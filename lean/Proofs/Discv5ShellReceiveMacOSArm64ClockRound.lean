import Proofs.Discv5ShellReceiveMacOSArm64ClockMachine

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline

def clockRoundBlock : List Instr :=
  [.dataProc2 .W64 .UDIV (.gpr 12) (.gpr 11) (.gpr 9),
   .dataProc3 .W64 .MSUB (.gpr 11) (.gpr 12) (.gpr 9) (.gpr 11),
   .addSubImm .W64 .SUBS .xzr (.gpr 11) 0 false,
   .condSelect .W64 .CSINC (.gpr 12) (.gpr 12) (.gpr 12) .EQ]

theorem clock_round_bytes : ((Linked.words.drop (140 / 4)).take 4).map decode =
    clockRoundBlock.map some := by decide +kernel

set_option maxHeartbeats 1200000 in
theorem clock_round_exact (base : Address) (s : State)
    (positive : s.readReg64 (.gpr 9) ≠ 0) :
    let gap := s.readReg64 (.gpr 11)
    let num := s.readReg64 (.gpr 9)
    let out := clockRoundBlock.foldl (fun t ins => (linkedProgram base).evalInst ins t) s
    out.pc = s.pc + 16 ∧ out.mem = s.mem ∧ out.status = s.status ∧ out.sp = s.sp ∧
      out.readReg64 .x0 = s.readReg64 .x0 ∧ out.readReg64 (.gpr 12) = nativeRound gap num := by
  simp only [clockRoundBlock, List.foldl_cons, List.foldl_nil]
  have nonzero : s.regs.regs 9#5 ≠ 0#64 := positive
  simp [Program.evalInst, execInstWithSvc, evalAddSub, execAddSubImm,
    State.readReg, State.readReg64, State.writeReg, State.writeReg64,
    State.advancePC, State.setPState, RegFile.read, RegFile.write,
    BitVec.add_assoc, BitVec.reduceAdd, nativeRound, nonzero, ConditionHolds]
  have cmpZero (v : Address) : (AddWithCarry64 v 18446744073709551615#64 true).2.z = (v == 0) :=
    Discv5.IPLAN.ARM64.cmp64_eq v 0
  simp only [cmpZero, beq_iff_eq]
  rfl

end Discv5.ShellReceive.MacOS.ARM64
