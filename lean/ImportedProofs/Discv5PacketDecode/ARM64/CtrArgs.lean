import ImportedProofs.Discv5PacketDecode.ARM64.PrepareMask

namespace Discv5.PacketDecode.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

private def move (r source : Reg) : Instr := .logicalShift .W64 .ORR r .xzr source .LSL 0
private def addImm (r base : Reg) (imm : BitVec 12) : Instr := .addSubImm .W64 .ADD r base imm false

def ctrArgsOps : List Instr :=
  [move .x0 .x20, addImm .x1 .x21 0, addImm .x2 .sp 0, addImm .x3 .sp 520]

def ctrArgs (s : State) : State :=
  ((((s.writeReg64 .x0 (s.readReg64 .x20)).writeReg64 .x1 (s.readReg64 .x21)).writeReg64 .x2 s.sp)
    |>.writeReg64 .x3 (s.sp + 520#64)).setPC (s.pc + 16#64)

theorem ctrArgs_checked (calls : CallWords) :
    checkStraightLine (fun addr => program addr calls) 156 ctrArgsOps = true := rfl

theorem ctrArgs_effect (s : State) : runDecoded ctrArgsOps s = ctrArgs s := by
  simp only [runDecoded, ctrArgsOps, show execInstWithSvc noSyscalls = execute from rfl]
  simp [ctrArgs, move, addImm, execute, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
    execAddSubImm, evalAddSub, State.setPC, State.advancePC, State.readReg, State.readReg64,
    State.writeReg, State.writeReg64, RegFile.read, RegFile.write, addWithCarry64_add, BitVec.add_assoc]

theorem ctrArgs_trace (s : State) : decodedEvents ctrArgsOps s =
    [sequential s.pc s.sp, sequential (s.pc + 4#64) s.sp,
      sequential (s.pc + 8#64) s.sp, sequential (s.pc + 12#64) s.sp] := by
  simp [ctrArgsOps, move, addImm, decodedEvents, instructionObservation, dataAccesses, sequential,
    execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
    execAddSubImm, evalAddSub, State.advancePC, State.readReg, State.readReg64,
    State.writeReg, State.writeReg64, RegFile.read, RegFile.write, addWithCarry64_add, BitVec.add_assoc]

theorem ctrArgs_linked {base copy ctr loadBE : Addr} {calls : CallWords} {s : State}
    (pc : s.pc = base + 156#64) (loaded : (program base calls).CodeLoaded s.mem)
    (live : s.status = .Running) :
    LinkedExecution (imageAt base copy ctr loadBE calls) s (decodedEvents ctrArgsOps s) (ctrArgs s) := by
  have ran := fragment (copy := copy) (ctr := ctr) (loadBE := loadBE) (ctrArgs_checked calls) pc loaded
    (show (runDecoded ctrArgsOps s).status = .Running by rw [ctrArgs_effect]; exact live)
  rwa [ctrArgs_effect] at ran

end Discv5.PacketDecode.ARM64
