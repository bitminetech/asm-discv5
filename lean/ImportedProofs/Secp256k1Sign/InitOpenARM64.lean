import ImportedProofs.Secp256k1Sign.InitBlocksARM64
import ImportedProofs.Secp256k1Sign.RecordEntryARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (saveCode frameMem enteredState enter_code)
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

structure Opened (s t : State) : Prop where
  pc : t.pc = s.pc + 52
  live : t.status = s.status
  stack : t.sp = s.sp - 2256
  memory : t.mem = frameMem s 96
  config : t.readReg64 .x19 = s.readReg64 .x0
  output : t.readReg64 .x21 = s.readReg64 .x1
  scratch : t.readReg64 .x20 = t.sp + 64
  dst : t.readReg64 .x0 = t.readReg64 .x20
  len : t.readReg64 .x1 = 2096

private theorem allocate_effect (s : State) :
    runDecoded [.addSubImm .W64 .SUB .sp .sp 2160 false] s =
      (s.writeReg64 .sp (s.sp - 2160)).advancePC := by
  simp [runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64]
  rw [show (18446744073709549455#64 : BitVec 64) = ~~~2160#64 from rfl, addWithCarry64_sub]


private theorem len_effect (s : State) :
    runDecoded [.moveWide .W64 .MOVZ .x1 2096 0] s = (s.writeReg64 .x1 2096).advancePC := rfl

theorem open_frame (s : State) (access : Discv5.Imported.Secp256k1LiftX.ARM64.SaveAccess s) :
    Opened s (runDecoded prepare s) := by
  unfold prepare
  rw [run_append, show runDecoded (saveCode 96) s = enteredState s 96 from
    enter_code s 96#64 access.aligned access.frameAligned access.saved]
  rw [run_cons,allocate_effect,run_cons,move_effect,run_cons,move_effect,
    run_cons,address_effect,run_cons,move_effect,len_effect]
  constructor
  all_goals simp (config := {decide := true}) [enteredState,State.setPC,State.advancePC,
    State.readReg64,State.writeReg64,RegFile.write,RegFile.read,State.setMem,BitVec.add_assoc,
    BitVec.sub_eq_add_neg]

end Discv5.Init.ARM64
