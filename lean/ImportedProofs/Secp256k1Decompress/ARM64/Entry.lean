import ImportedProofs.Secp256k1Decompress.ARM64.Code
import ImportedProofs.Secp256k1LiftX.ARM64.Entry

namespace Discv5.Imported.Secp256k1Decompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (saveCode frameMem enteredState enter_code)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.ChaCha20.ARM64 (execute)
open Secp256k1LiftX.ARM64 (SaveAccess)

structure Opened (s t : State) : Prop where
  pc : t.pc = s.pc + 0x30#64
  stack : t.sp = s.sp - 256#64
  memory : t.mem = frameMem s 96#64
  output : t.readReg64 .x20 = s.readReg64 .x1
  childInput : t.readReg64 .x1 = s.readReg64 .x0
  childOutput : t.readReg64 .x0 = t.sp
  live : t.status = s.status

set_option maxRecDepth 16000 in
set_option maxHeartbeats 7000000 in
theorem open_frame (s : State) (access : SaveAccess s) :
    Opened s (runDecoded entry s) := by
  rw [entry, run_append, show runDecoded (saveCode 96) s = enteredState s 96 from
    enter_code s 96#64 access.aligned access.frameAligned access.saved]
  have subtract : (Arm64.AddWithCarry64 (s.sp - 96#64) 18446744073709551455#64 true).1 = s.sp - 256#64 := by
    rw [show (18446744073709551455#64 : BitVec 64) = ~~~160#64 from rfl,
      addWithCarry64_sub, BitVec.sub_sub]
    rfl
  constructor <;>
    simp (config := {decide := true}) [setup, enteredState, mov, address, runDecoded,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execLogicalShift,
      Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.setPC, Arm64.State.advancePC,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.write, Arm64.RegFile.read,
      Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x19, Arm64.Reg.x20,
      Arm64.State.setMem, subtract, addWithCarry64_add, BitVec.add_assoc]

theorem reject_step (s : State) :
    execute rejectGate s =
      if s.readReg64 .x0 = 0#64 then s.advancePC else s.setPC (s.pc + 96#64) := by
  simp [rejectGate, execute, Arm64.execInstWithSvc, Arm64.State.readReg64, Arm64.State.readReg]

end Discv5.Imported.Secp256k1Decompress.ARM64
