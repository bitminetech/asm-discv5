import ImportedProofs.Secp256k1Sign.StepCallARM64
import ImportedProofs.Secp256k1Sign.RecordEntryARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.HMACSHA256.ARM64 (saveCode frameMem enteredState enter_code)

def prepare : List Instr := saveCode 96 ++ [mov .x19 .x0,mov .x20 .x1,mov .x21 .x2,
  mov (.gpr 22) .x3,mov (.gpr 23) .x4,.moveWide .W64 .MOVZ .x0 1 0]

theorem open_decoded (l : LinkLayout) : (instructions l).take 13 = prepare := rfl

structure Opened (s t : State) : Prop where
  pc : t.pc = s.pc + 52
  live : t.status = s.status
  stack : t.sp = s.sp - 96
  memory : t.mem = frameMem s 96
  node : t.readReg64 .x19 = s.readReg64 .x0
  tick : t.readReg64 .x20 = s.readReg64 .x1
  events : t.readReg64 .x21 = s.readReg64 .x2
  scratch : t.readReg64 (.gpr 22) = s.readReg64 .x3
  actions : t.readReg64 (.gpr 23) = s.readReg64 .x4
  short : t.readReg64 .x0 = 1

theorem move_imm (s : State) (r : Reg) (v : BitVec 16) :
    runDecoded [.moveWide .W64 .MOVZ r v 0] s =
      (s.writeReg64 r (v.zeroExtend 64)).advancePC := by
  simp [runDecoded,execInstWithSvc,execMoveWide,State.writeReg]

theorem open_frame (s : State) (access : Discv5.Imported.Secp256k1LiftX.ARM64.SaveAccess s) :
    Opened s (runDecoded prepare s) := by
  unfold prepare
  rw [run_append, show runDecoded (saveCode 96) s = enteredState s 96 from
    enter_code s 96#64 access.aligned access.frameAligned access.saved]
  rw [run_cons,move_effect,run_cons,move_effect,run_cons,move_effect,
    run_cons,move_effect,run_cons,move_effect,move_imm]
  constructor
  all_goals simp (config := {decide := true}) [enteredState,State.setPC,State.advancePC,
    State.readReg64,State.writeReg64,RegFile.write,RegFile.read,State.setMem,BitVec.add_assoc,
    BitVec.sub_eq_add_neg]

end Discv5.Step.ARM64
