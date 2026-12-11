import ImportedProofs.Discv5HashARM64.Dispatch

namespace Discv5.Hash.ARM64

open Arm64
open Crypto.ARM64.Imported (addWithCarry64_add)
open Crypto.Keccak256.ARM64 (runRoundCode)

def prepare : List Instr :=
  [.logicalShift .W64 .ORR .x19 .xzr .x2 .LSL 0,
   .logicalShift .W64 .ORR .x20 .xzr .x3 .LSL 0,
   .moveWide .W64 .MOVZ .x9 328 0,
   .str .X64 .x9 (.Offset .sp 0),
   .moveWide .W64 .MOVZ .x9 24 0,
   .str .X64 .x9 (.Offset .sp 8),
   .str .X64 .x1 (.Offset .sp 16),
   .logicalShift .W64 .ORR .x2 .xzr .x1 .LSL 0,
   .logicalShift .W64 .ORR .x1 .xzr .x0 .LSL 0,
   .addSubImm .W64 .ADD .x0 .sp 24 false]

theorem prepare_decoded (calls : CallWords) :
    ((words calls).drop 8 |>.take 10).map decode = prepare.map some := by
  exact (show [decode 0xaa0203f3, decode 0xaa0303f4, decode 0xd2802909, decode 0xf90003e9,
    decode 0xd2800309, decode 0xf90007e9, decode 0xf9000be1, decode 0xaa0103e2, decode 0xaa0003e1,
    decode 0x910063e0] = prepare.map some from by decide +kernel)

def inputHeader (s : State) : Memory :=
  ((s.mem.write64 s.sp 328#64).write64 (s.sp + 8#64) 24#64).write64
    (s.sp + 16#64) (s.readReg64 .x1)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
set_option linter.unusedSimpArgs false in
theorem prepare_effect (s : State) (aligned : s.spAligned = true)
    (size : s.mem.canWrite s.sp 8 = true)
    (offset : s.mem.canWrite (s.sp + 8#64) 8 = true)
    (count : s.mem.canWrite (s.sp + 16#64) 8 = true) :
    let savedDigest := s.writeReg64 .x19 (s.readReg64 .x2)
    let savedSelector := savedDigest.writeReg64 .x20 (s.readReg64 .x3)
    let scratch := savedSelector.writeReg64 .x9 24#64
    let length := scratch.writeReg64 .x2 (s.readReg64 .x1)
    let source := length.writeReg64 .x1 (s.readReg64 .x0)
    let dest := source.writeReg64 .x0 (s.sp + 24#64)
    runRoundCode prepare s = (dest.setMem (inputHeader s)).setPC (s.pc + 40#64) := by
  change (s.sp &&& 15#64 == 0#64) = true at aligned
  simp (config := { decide := true })
    [prepare, runRoundCode, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execLogicalShift,
      Arm64.execMoveWide, Arm64.execStr, Arm64.evalAddSub, Arm64.evalLogical, Arm64.shiftVal,
      Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.advancePC,
      Arm64.State.setPC, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x9,
      Arm64.Reg.x19, Arm64.Reg.x20, Arm64.State.setMem, Arm64.Memory.writeSized,
      Arm64.State.spAligned, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      inputHeader, addWithCarry64_add, BitVec.add_assoc, aligned, size, offset, count,
      Crypto.ARM64.Imported.canWrite_write64]
  funext i
  by_cases duplicate : i = 9#5 <;> simp [duplicate]

end Discv5.Hash.ARM64
