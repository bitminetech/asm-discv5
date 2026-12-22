import ImportedProofs.Secp256k1Sign.WhoBlocksARM64
import ImportedProofs.Secp256k1Sign.RecordEntryARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (saveCode frameMem enteredState enter_code)
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.P256.ModPow.ARM64 (address)

def prepare : List Instr := saveCode 96 ++ [mov (.gpr 28) .x0,address .x1 (.gpr 28) 152]

theorem open_decoded (l : LinkLayout) : block l (.args .findRequest) = prepare := rfl

structure Opened (s t : State) : Prop where
  pc : t.pc = s.pc + 36
  live : t.status = s.status
  stack : t.sp = s.sp - 96
  memory : t.mem = frameMem s 96
  scratch : t.readReg64 (.gpr 28) = s.readReg64 .x0
  context : t.readReg64 .x0 = s.readReg64 .x0
  needle : t.readReg64 .x1 = s.readReg64 .x0 + 152

theorem open_frame (s : State) (access : Discv5.Imported.Secp256k1LiftX.ARM64.SaveAccess s) :
    Opened s (runDecoded prepare s) := by
  unfold prepare
  rw [run_append, show runDecoded (saveCode 96) s = enteredState s 96 from
    enter_code s 96#64 access.aligned access.frameAligned access.saved]
  rw [run_cons,move_effect,address_effect]
  constructor
  all_goals simp (config := {decide := true}) [enteredState,State.setPC,State.advancePC,
    State.readReg64,State.writeReg64,RegFile.write,RegFile.read,State.setMem,BitVec.add_assoc,
    BitVec.sub_eq_add_neg]

end Discv5.OnWhoareyou.ARM64
