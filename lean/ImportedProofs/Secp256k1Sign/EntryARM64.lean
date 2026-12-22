import ImportedProofs.Secp256k1LiftX.ARM64.Entry
import ImportedProofs.Secp256k1Sign.StatusARM64

namespace Discv5.IDSign.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (saveCode frameMem enteredState enter_code)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine run_append)

open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)

def domainAddress (pc : BitVec 64) := pc - 0x198

def entryCode : List Instr := saveCode 96 ++ prepare

theorem entry_decoded (layout : LinkLayout) : checkStraightLine (image layout) 0 entryCode = true := by
  cases layout <;> decide +kernel

structure Opened (s t : State) : Prop where
  pc : t.pc = s.pc + 0x40
  stack : t.sp = s.sp - 288
  memory : t.mem = frameMem s 96
  privateKey : t.readReg64 .x19 = s.readReg64 .x0
  challenge : t.readReg64 .x21 = s.readReg64 .x1
  ephemeral : t.readReg64 .x22 = s.readReg64 .x2
  destination : t.readReg64 .x23 = s.readReg64 .x3
  output : t.readReg64 .x24 = s.readReg64 .x4
  copyDestination : t.readReg64 .x0 = t.sp
  copySource : t.readReg64 .x1 = domainAddress s.pc
  copyLength : t.readReg64 .x2 = 27
  live : t.status = s.status

private theorem allocate_effect (s : State) :
    runDecoded [.addSubImm .W64 .SUB .sp .sp 192 false] s =
      (s.writeReg64 .sp (s.sp - 192)).advancePC := by
  simp [runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64]
  rw [show (18446744073709551423#64 : BitVec 64) = ~~~192#64 from rfl, addWithCarry64_sub]

private theorem adr_effect (s : State) :
    runDecoded [.adr false .x1 (-0x1d0)] s =
      (s.writeReg64 .x1 (s.pc - 0x1d0)).advancePC := by
  simp [runDecoded, Arm64.execInstWithSvc, BitVec.sub_eq_add_neg]

private theorem length_effect (s : State) :
    runDecoded [.moveWide .W64 .MOVZ .x2 27 0] s = (s.writeReg64 .x2 27).advancePC := by
  rfl

set_option linter.unusedSimpArgs false in
theorem open_frame (s : State) (access : Discv5.Imported.Secp256k1LiftX.ARM64.SaveAccess s) :
    Opened s (runDecoded entryCode s) := by
  rw [entryCode, run_append, show runDecoded (saveCode 96) s = enteredState s 96 from
    enter_code s 96#64 access.aligned access.frameAligned access.saved]
  unfold prepare
  rw [run_cons, allocate_effect]
  change Opened s (runDecoded ([mov (.gpr 19) (.gpr 0), mov (.gpr 21) (.gpr 1),
    mov (.gpr 22) (.gpr 2), mov (.gpr 23) (.gpr 3),
    mov (.gpr 24) (.gpr 4), address .x0 .sp 0, .adr false .x1 (-0x1d0),
    .moveWide .W64 .MOVZ .x2 27 0]) _)
  rw [run_cons, move_effect, run_cons, move_effect, run_cons, move_effect,
    run_cons, move_effect, run_cons, move_effect,
    run_cons, address_effect, run_cons, adr_effect, length_effect]
  constructor <;>
    simp (config := {decide := true}) [enteredState, runDecoded, Arm64.State.setPC,
      Arm64.State.advancePC, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.RegFile.write, Arm64.RegFile.read, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2,
      Arm64.Reg.x3, Arm64.Reg.x4, Arm64.Reg.x19, Arm64.Reg.x21, Arm64.Reg.x22,
      Arm64.Reg.x23, Arm64.Reg.x24, Arm64.State.setMem, BitVec.add_assoc, domainAddress,
      BitVec.sub_sub, BitVec.sub_eq_add_neg]

end Discv5.IDSign.ARM64
