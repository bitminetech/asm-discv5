import ImportedProofs.Secp256k1Sign.RecordCallARM64
import ImportedProofs.Secp256k1Sign.EntryARM64

namespace Discv5.RecordBuild.ARM64
open Arm64
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (saveCode frameMem enteredState enter_code)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine run_append)

open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)


structure Opened (s t : State) : Prop where
  pc : t.pc = s.pc + 0x2c
  stack : t.sp = s.sp - 2208
  memory : t.mem = frameMem s 96
  state : t.readReg64 .x19 = s.readReg64 .x0
  payload : t.readReg64 .x0 = t.sp
  sequence : t.readReg64 .x1 = t.mem.read64 (s.readReg64 .x0 + 104)
  live : t.status = s.status

private theorem allocate_effect (s : State) :
    runDecoded [.addSubImm .W64 .SUB .sp .sp 2112 false] s =
      (s.writeReg64 .sp (s.sp - 2112)).advancePC := by
  simp [runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64]
  rw [show (18446744073709549503#64 : BitVec 64) = ~~~2112#64 from rfl, addWithCarry64_sub]


theorem read_word (s : State) (dst src : BitVec 5) (off : BitVec 64)
    (dstOK : dst ≠ 31#5) (readable : s.mem.canRead (s.readReg64 (.gpr src) + off) 8 = true) :
    runDecoded [.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off)] s =
      (s.writeReg64 (.gpr dst) (s.mem.read64 (s.readReg64 (.gpr src) + off))).advancePC := by
  simp [runDecoded,execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    MemWidth.bytes, Memory.readSized, State.writeReg, State.writeReg64, readable, dstOK]

set_option maxHeartbeats 2000000
theorem open_frame (s : State) (access : Discv5.Imported.Secp256k1LiftX.ARM64.SaveAccess s)
    (read : (frameMem s 96).canRead (s.readReg64 .x0 + 104) 8 = true) :
    Opened s (runDecoded prepare s) := by
  unfold prepare
  rw [run_append, show runDecoded (saveCode 96) s = enteredState s 96 from
    enter_code s 96#64 access.aligned access.frameAligned access.saved]
  rw [run_cons,allocate_effect,run_cons,move_effect,run_cons,address_effect]
  unfold Reg.x1 Reg.x19
  rw [read_word _ 1#5 19#5 104 (by decide)]
  constructor
  all_goals simp (config := {decide := true}) [enteredState,State.setPC,State.advancePC,
    State.readReg64,State.writeReg64,RegFile.write,RegFile.read,
    State.setMem,BitVec.add_assoc,BitVec.sub_eq_add_neg] <;> exact read

end Discv5.RecordBuild.ARM64
