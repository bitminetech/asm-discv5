import ImportedProofs.Secp256k1Sign.RecordChangeCodeARM64
import ImportedProofs.Secp256k1Sign.RecordEntryARM64

namespace Discv5.RecordChange.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (saveCode frameMem enteredState enter_code)
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

structure Opened (s t : State) : Prop where
  pc : t.pc = s.pc + 60
  live : t.status = s.status
  stack : t.sp = s.sp - 96
  memory : t.mem = frameMem s 96
  scratch : t.readReg64 .x28 = s.readReg64 .x0
  event : t.readReg64 .x19 = s.readReg64 .x1
  state : t.readReg64 .x20 = t.mem.read64 (s.readReg64 .x0 + 8)
  temporary : t.readReg64 .x21 = s.readReg64 .x0 + 11016
  dst : t.readReg64 .x0 = t.readReg64 .x21
  src : t.readReg64 .x1 = t.readReg64 .x20 + 496
  len : t.readReg64 .x2 = 1544

private theorem offset_effect (s : State) :
    runDecoded [.moveWide .W64 .MOVZ .x21 11016 0] s = (s.writeReg64 .x21 11016).advancePC := rfl

private theorem tmp_effect (s : State) :
    runDecoded [.addSubShift .W64 .ADD .x21 .x28 .x21 .LSL 0] s =
      (s.writeReg64 .x21 (s.readReg64 .x28 + s.readReg64 .x21)).advancePC := by
  simp [runDecoded,execInstWithSvc,execAddSubShift,shiftVal,shift64,evalAddSub,State.readReg,
    State.writeReg,addWithCarry64_add]

private theorem len_effect (s : State) :
    runDecoded [.moveWide .W64 .MOVZ .x2 1544 0] s = (s.writeReg64 .x2 1544).advancePC := rfl

theorem open_frame (s : State) (access : Discv5.Imported.Secp256k1LiftX.ARM64.SaveAccess s)
    (read : (frameMem s 96).canRead (s.readReg64 .x0 + 8) 8 = true) :
    Opened s (runDecoded prepare s) := by
  unfold prepare
  rw [run_append, show runDecoded (saveCode 96) s = enteredState s 96 from
    enter_code s 96#64 access.aligned access.frameAligned access.saved]
  rw [run_cons,move_effect,run_cons,move_effect,run_cons]
  have load (q : State) (h : q.mem.canRead (q.readReg64 .x28 + 8) 8 = true) :
      runDecoded [.ldr .W64 .X64 false .x20 (.Offset .x28 8)] q =
      (q.writeReg64 .x20 (q.mem.read64 (q.readReg64 .x28 + 8))).advancePC :=
    read_word q 20 28 8 (by decide) h
  rw [load _ (by exact read),run_cons,offset_effect,run_cons,tmp_effect,run_cons,move_effect,
    run_cons,address_effect,len_effect]
  constructor
  all_goals simp (config := {decide := true}) [enteredState,State.setPC,State.advancePC,
    State.readReg64,State.writeReg64,RegFile.write,RegFile.read,State.setMem,BitVec.add_assoc,
    BitVec.sub_eq_add_neg]

end Discv5.RecordChange.ARM64
