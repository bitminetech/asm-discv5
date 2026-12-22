import ImportedProofs.Secp256k1Sign.DatagramBlocksARM64
import ImportedProofs.Secp256k1Sign.RecordEntryARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (saveCode frameMem enteredState enter_code)
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.P256.ModPow.ARM64 (address)

private theorem imm (s : State) (r : Reg) (v : BitVec 16) :
    runDecoded [.moveWide .W64 .MOVZ r v 0] s =
      (s.writeReg64 r (v.zeroExtend 64)).advancePC := by
  simp [runDecoded,execInstWithSvc,execMoveWide,State.writeReg]

def prepare : List Instr := saveCode 96 ++ [mov (.gpr 28) .x0,mov .x19 .x1,
    address .x0 (.gpr 28) 32,address .x1 .x19 16,.moveWide .W64 .MOVZ .x2 32 0]

theorem open_decoded (l : LinkLayout) : block l .entry = prepare := rfl

structure Opened (s t : State) : Prop where
  pc : t.pc = s.pc + 48
  live : t.status = s.status
  stack : t.sp = s.sp - 96
  memory : t.mem = frameMem s 96
  scratch : t.readReg64 (.gpr 28) = s.readReg64 .x0
  event : t.readReg64 .x19 = s.readReg64 .x1
  destination : t.readReg64 .x0 = s.readReg64 .x0 + 32
  source : t.readReg64 .x1 = s.readReg64 .x1 + 16
  length : t.readReg64 .x2 = 32

theorem open_frame (s : State) (access : Discv5.Imported.Secp256k1LiftX.ARM64.SaveAccess s) :
    Opened s (runDecoded prepare s) := by
  unfold prepare
  rw [run_append, show runDecoded (saveCode 96) s = enteredState s 96 from
    enter_code s 96#64 access.aligned access.frameAligned access.saved]
  rw [run_cons,move_effect,run_cons,move_effect,run_cons,address_effect,run_cons,address_effect,imm]
  constructor
  all_goals simp (config := {decide := true}) [enteredState,State.setPC,State.advancePC,
    State.readReg64,State.writeReg64,RegFile.write,RegFile.read,State.setMem,BitVec.add_assoc,
    BitVec.sub_eq_add_neg]

end Discv5.OnDatagram.ARM64
