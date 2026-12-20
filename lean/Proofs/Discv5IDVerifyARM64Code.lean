import Proofs.Discv5IDVerifyARM64Entry
import Proofs.P256ModPow.ARMSystemFrame
import ImportedProofs.Secp256k1Verify.ARM64.Exit

namespace Discv5.IDVerify.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (restoreCode return_code restoreState restoreRegs savedRegister restored_register)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.Poly1305.ARM64 (checkStraightLine run_append)

def challengeCode : List Instr := [mov .x1 .x21, .moveWide .W64 .MOVZ .x2 63 0]
def ephemeralCode : List Instr := [mov .x1 .x22, .moveWide .W64 .MOVZ .x2 33 0]
def destinationCode : List Instr := [mov .x1 .x23, .moveWide .W64 .MOVZ .x2 32 0]
def hashCode : List Instr :=
  [address .x0 .sp 0, .moveWide .W64 .MOVZ .x1 155 0, address .x2 .sp 160,
    .moveWide .W64 .MOVZ .x3 0 0]
def verifyCode : List Instr :=
  [mov .x0 .x19, address .x1 .sp 160, address .x2 .x20 96, mov .x3 .x24]
def statusCode : List Instr := [.moveWide .W64 .MOVZ .x0 2 0]
def leave : List Instr := [address .sp .sp 192] ++ restoreCode 96

theorem body_decoded (layout : LinkLayout) :
    checkStraightLine (image layout) 0x48 challengeCode = true ∧
    checkStraightLine (image layout) 0x54 ephemeralCode = true ∧
    checkStraightLine (image layout) 0x60 destinationCode = true ∧
    checkStraightLine (image layout) 0x6c hashCode = true ∧
    checkStraightLine (image layout) 0x80 verifyCode = true ∧
    checkStraightLine (image layout) 0x98 statusCode = true ∧
    checkStraightLine (image layout) 0x9c leave = true := by
  cases layout <;> decide +kernel

def copySetup (s : State) (source : Reg) (length : BitVec 16) : State :=
  ((s.writeReg64 .x1 (s.readReg64 source)).writeReg64 .x2 (length.zeroExtend 64)).setPC (s.pc + 8)

theorem copy_setup_effect (s : State) (source : BitVec 5) (length : BitVec 16) :
    runDecoded [mov .x1 (.gpr source), .moveWide .W64 .MOVZ .x2 length 0] s =
      copySetup s (.gpr source) length := by
  change runDecoded [mov (.gpr 1) (.gpr source), .moveWide .W64 .MOVZ .x2 length 0] s = _
  rw [run_cons, move_effect]
  simp [copySetup, runDecoded, Arm64.execInstWithSvc, Arm64.execMoveWide, Arm64.State.advancePC,
    Arm64.State.setPC, Arm64.State.writeReg, Arm64.State.writeReg64, BitVec.add_assoc]

def hashSetup (s : State) : State :=
  let args := ((s.writeReg64 .x0 s.sp).writeReg64 .x1 155).writeReg64 .x2 (s.sp + 160)
  (args.writeReg64 .x3 0).setPC (s.pc + 16)

set_option linter.unusedSimpArgs false in
theorem hash_setup_effect (s : State) : runDecoded hashCode s = hashSetup s := by
  rw [hashCode, run_cons, address_effect]
  have move155 (u : State) : runDecoded [.moveWide .W64 .MOVZ .x1 155 0] u =
      (u.writeReg64 .x1 155).advancePC := rfl
  have move0 (u : State) : runDecoded [.moveWide .W64 .MOVZ .x3 0 0] u =
      (u.writeReg64 .x3 0).advancePC := rfl
  rw [run_cons, move155, run_cons, address_effect, move0]
  simp [hashSetup, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC,
    Arm64.State.advancePC, BitVec.add_assoc]

def verifySetup (s : State) : State :=
  let args := (s.writeReg64 .x0 (s.readReg64 .x19)).writeReg64 .x1 (s.sp + 160)
  ((args.writeReg64 .x2 (s.readReg64 .x20 + 96)).writeReg64 .x3 (s.readReg64 .x24)).setPC
    (s.pc + 16)

set_option linter.unusedSimpArgs false in
theorem verify_setup_effect (s : State) : runDecoded verifyCode s = verifySetup s := by
  change runDecoded [mov (.gpr 0) (.gpr 19), address .x1 .sp 160, address .x2 .x20 96,
    mov (.gpr 3) (.gpr 24)] s = _
  rw [run_cons, move_effect, run_cons, address_effect, run_cons, address_effect, move_effect]
  simp [verifySetup, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

def statusBranch : Instr := .cbz .W64 false .x0 8

theorem status_branch_effect (s : State) :
    runDecoded [statusBranch] s =
      if s.readReg64 .x0 = 0 then s.setPC (s.pc + 8) else s.advancePC := by
  simp [statusBranch, runDecoded, Arm64.execInstWithSvc, Arm64.State.readReg64, Arm64.State.readReg]

theorem status_effect (s : State) :
    runDecoded statusCode s = (s.writeReg64 .x0 2).advancePC := rfl

def popped (s : State) : State := (s.writeReg64 .sp (s.sp + 192)).advancePC

theorem pop_effect (s : State) : runDecoded [address .sp .sp 192] s = popped s := by
  simp [address, popped, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.readReg, addWithCarry64_add]
  rfl

structure ExitAccess (s : State) : Prop where
  aligned : (s.sp + 192#64) &&& 15#64 = 0#64
  readable : ∀ i : Fin 12, s.mem.canRead (s.sp + 192#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

structure Exited (s t : State) : Prop where
  stack : t.sp = s.sp + 288
  pc : t.pc = s.mem.read64 (s.sp + 200)
  status : t.readReg64 .x0 = s.readReg64 .x0
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) =
    s.mem.read64 (s.sp + 192 + BitVec.ofNat 64 (8 * i.val))
  memory : t.mem = s.mem
  live : t.status = s.status

set_option maxHeartbeats 2000000 in
theorem exit_effect (s : State) (access : ExitAccess s) : Exited s (runDecoded leave s) := by
  rw [leave, run_append, pop_effect, return_code _ _ (beq_iff_eq.mpr access.aligned) access.readable]
  refine ⟨?_, ?_, ?_, fun i => restored_register (popped s) 96 i, rfl, rfl⟩
  · change s.sp + 192#64 + 96#64 = s.sp + 288#64
    rw [BitVec.add_assoc]
    rfl
  · change s.mem.read64 (s.sp + 192#64 + 8#64) = _
    rw [BitVec.add_assoc]
    rfl
  · change (restoreState (popped s) 96).readReg64 .x0 = (popped s).readReg64 .x0
    simp (config := {decide := true}) [restoreState, restoreRegs, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.setPC]

open Crypto.P256.ModPow.ARM64 (SystemFrame keepPlatformRegister)
open Crypto.AES128CTR.ARM64 (RegisterFrame preservesRegisters instruction_register_frame)

theorem wrapper_platform (s : State) (code : List Instr)
    (safe : code.all (preservesRegisters keepPlatformRegister) = true) :
    SystemFrame s (runDecoded code s) := by
  induction code generalizing s with
  | nil => exact RegisterFrame.refl _ _
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at safe
    rw [run_cons]
    exact (instruction_register_frame _ _ _ safe.1).trans (ih _ safe.2)

theorem hash_setup_platform (s : State) : SystemFrame s (hashSetup s) := by
  rw [← hash_setup_effect]
  exact wrapper_platform s hashCode (by decide +kernel)

theorem verify_setup_platform (s : State) : SystemFrame s (verifySetup s) := by
  rw [← verify_setup_effect]
  exact wrapper_platform s verifyCode (by decide +kernel)

theorem copy_setup_platform (s : State) (source : BitVec 5) (length : BitVec 16) :
    SystemFrame s (copySetup s (.gpr source) length) := by
  rw [← copy_setup_effect]
  exact wrapper_platform s _ rfl

end Discv5.IDVerify.ARM64
