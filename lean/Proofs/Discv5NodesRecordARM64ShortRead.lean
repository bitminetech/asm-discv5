import Proofs.Discv5NodesRecordARM64DistanceLoan

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

set_option maxRecDepth 15000
set_option maxHeartbeats 1800000

theorem load_count (s : State) (base : Address)
    (allowed : s.mem.canRead (s.readReg64 (.gpr 20)+136#64) 1 = true) :
    (program base).evalInst instructions[65]! s =
      update s 10 ((s.mem.read8 (s.readReg64 (.gpr 20)+136#64)).zeroExtend 64) (s.pc+4#64) := by
  change (program base).evalInst (.ldr .W32 .B8 false (.gpr 10) (.Offset (.gpr 20) 136)) s = _
  change s.mem.canRead (s.regs.read 20#5+136#64) 1 = true at allowed
  simp [Program.evalInst,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,allowed,State.readReg64,State.writeReg,
    State.advancePC,update,BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le]
  rfl

theorem load_half (s : State) (base : Address)
    (allowed : s.mem.canRead (s.readReg64 (.gpr 11)) 2 = true) :
    (program base).evalInst instructions[68]! s =
      update (s.writeReg64 (.gpr 11) (s.readReg64 (.gpr 11)+2#64)) 12
        (half s.mem.read8 (s.readReg64 (.gpr 11))) (s.pc+4#64) := by
  change (program base).evalInst (.ldr .W32 .H16 false (.gpr 12) (.PostIndex (.gpr 11) 2)) s = _
  change s.mem.canRead (s.regs.read 11#5) 2 = true at allowed
  simp [Program.evalInst,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.readSized,allowed,State.readReg64,State.writeReg,
    State.advancePC,update,half,Memory.read16,BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le]
  rfl

end Discv5.NodesRecord.ARM64
