import ImportedProofs.Secp256k1Verify.ARM64.Code
import ImportedProofs.Secp256k1LiftX.ARM64.Entry

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (saveCode frameMem enteredState enter_code)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine run_append)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.ChaCha20.ARM64 (execute)
open Secp256k1LiftX.ARM64 (SaveAccess)

def image := routineImage instructions

def setup : List Instr :=
  [.addSubImm .W64 .SUB .sp .sp 832 false, mov .x19 .x0, mov .x20 .x1,
   mov .x21 .x2, mov .x22 .x3, .adr false .x26 0x1280,
   address .x0 .sp 0, mov .x1 .x19]

def entryCode : List Instr := saveCode 96 ++ setup

def liftCall : Instr := .bl 0x2e4

theorem entry_checked : checkStraightLine image 0 entryCode = true := by decide +kernel

theorem lift_call_checked : Crypto.Poly1305.ARM64.decodeAt image 0x3c = some liftCall := by decide +kernel

structure Opened (s t : State) : Prop where
  pc : t.pc = s.pc + 0x3c
  stack : t.sp = s.sp - 928
  memory : t.mem = frameMem s 96
  publicKey : t.readReg64 .x1 = s.readReg64 .x0
  hashPtr : t.readReg64 .x20 = s.readReg64 .x1
  signaturePtr : t.readReg64 .x21 = s.readReg64 .x2
  outputPtr : t.readReg64 .x22 = s.readReg64 .x3
  orderPtr : t.readReg64 .x26 = s.pc + BitVec.ofNat 64 orderRecordOffset
  childOutput : t.readReg64 .x0 = t.sp
  live : t.status = s.status

set_option maxRecDepth 16000 in
set_option maxHeartbeats 7000000 in
theorem open_frame (s : State) (access : SaveAccess s) :
    Opened s (runDecoded entryCode s) := by
  rw [entryCode, run_append, show runDecoded (saveCode 96) s = enteredState s 96 from
    enter_code s 96#64 access.aligned access.frameAligned access.saved]
  have subtract : (Arm64.AddWithCarry64 (s.sp - 96#64) 18446744073709550783#64 true).1 =
      s.sp - 928#64 := by
    rw [show (18446744073709550783#64 : BitVec 64) = ~~~832#64 from rfl,
      addWithCarry64_sub, BitVec.sub_sub]
    rfl
  constructor <;>
    simp (config := {decide := true}) [setup, enteredState, mov, address, runDecoded,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execLogicalShift,
      Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.setPC, Arm64.State.advancePC,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.write, Arm64.RegFile.read,
      Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.x19, Arm64.Reg.x20,
      Arm64.Reg.x21, Arm64.Reg.x22, Arm64.Reg.x26, Arm64.State.setMem, subtract,
      addWithCarry64_add, BitVec.add_assoc, orderRecordOffset]

def rejectGate : Instr := .cbz .W64 true .x0 0x2c0

theorem reject_gate_checked : Crypto.Poly1305.ARM64.decodeAt image 0x40 = some rejectGate := by decide +kernel

theorem reject_step (s : State) :
    execute rejectGate s =
      if s.readReg64 .x0 = 0 then s.advancePC else s.setPC (s.pc + 0x2c0) := by
  simp [rejectGate, execute, Arm64.execInstWithSvc, Arm64.State.readReg64, Arm64.State.readReg]

end Discv5.Imported.Secp256k1Verify.ARM64
