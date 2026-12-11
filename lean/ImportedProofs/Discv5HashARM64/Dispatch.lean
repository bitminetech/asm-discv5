import ImportedProofs.Discv5HashARM64.Model

namespace Discv5.Hash.ARM64

open Arm64
open Crypto.ARM64.Imported (addWithCarry64_add)
open Crypto.Keccak256.ARM64 (runRoundCode)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem dispatch_effect (cpu : State) :
    runRoundCode dispatch cpu =
      ((cpu.writeReg64 .x0 cpu.sp).writeReg64 .x1 (cpu.readReg64 .x19)).setPC
        (cpu.pc + (if cpu.readReg64 .x20 = 0#64 then 12#64 else 20#64)) := by
  by_cases SHA : cpu.readReg64 .x20 = 0#64 <;>
    simp (config := { decide := true })
      [dispatch, runRoundCode, Arm64.execInstWithSvc, Arm64.execAddSubImm,
        Arm64.execLogicalShift, Arm64.evalAddSub, Arm64.evalLogical, Arm64.shiftVal,
        Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.advancePC,
        Arm64.State.setPC, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read,
        Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x19, Arm64.Reg.x20,
        addWithCarry64_add, BitVec.add_assoc] at *
  all_goals simp_all

end Discv5.Hash.ARM64
