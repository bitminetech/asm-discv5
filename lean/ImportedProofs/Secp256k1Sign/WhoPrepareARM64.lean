import ImportedProofs.Secp256k1Sign.WhoDrawARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 7000000
set_option maxRecDepth 48000

open private imm add_offset from ImportedProofs.Secp256k1Sign.WhoDrawARM64

def copyLocalArgs : List Instr :=
  [.moveWide .W64 .MOVZ .x0 11016 0,
   .addSubShift .W64 .ADD .x0 (.gpr 28) .x0 .LSL 0,
   address .x1 .x20 72,
   .moveWide .W64 .MOVZ .x2 32 0]

theorem copy_local_decoded (l : LinkLayout) :
    block l (.args .copyLocal) = copyLocalArgs := rfl

theorem prepare_copy_local (s : State) :
    let t := runDecoded copyLocalArgs s
    t.pc = s.pc + 16 ∧
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.sp = s.sp ∧
    t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
    t.readReg64 .x0 = s.readReg64 (.gpr 28) + 11016 ∧
    t.readReg64 .x1 = s.readReg64 .x20 + 72 ∧
    t.readReg64 .x2 = 32 := by
  rw [copyLocalArgs,run_cons,imm,run_cons,add_offset,run_cons,address_effect,imm]
  simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,BitVec.add_assoc]

def copyRemoteArgs : List Instr :=
  [mov .x1 .x19,
   .moveWide .W64 .MOVZ .x2 32 0]

theorem copy_remote_decoded (l : LinkLayout) :
    block l (.args .copyRemote) = copyRemoteArgs := rfl

theorem prepare_copy_remote (s : State) :
    let t := runDecoded copyRemoteArgs s
    t.pc = s.pc + 8 ∧
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.sp = s.sp ∧
    t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
    t.readReg64 .x0 = s.readReg64 .x0 ∧
    t.readReg64 .x1 = s.readReg64 .x19 ∧
    t.readReg64 .x2 = 32 := by
  rw [copyRemoteArgs,run_cons,move_effect,imm]
  simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,BitVec.add_assoc]

def deriveArgs : List Instr :=
  [.moveWide .W64 .MOVZ .x0 13096 0,
   .addSubShift .W64 .ADD .x0 (.gpr 28) .x0 .LSL 0,
   address .x1 .x19 32,
   mov .x2 (.gpr 23),
   .moveWide .W64 .MOVZ .x3 11016 0,
   .addSubShift .W64 .ADD .x3 (.gpr 28) .x3 .LSL 0,
   .moveWide .W64 .MOVZ .x4 13064 0,
   .addSubShift .W64 .ADD .x4 (.gpr 28) .x4 .LSL 0]

theorem derive_decoded (l : LinkLayout) :
    block l (.args .derive) = deriveArgs := rfl

theorem prepare_derive (s : State) :
    let t := runDecoded deriveArgs s
    t.pc = s.pc + 32 ∧
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.sp = s.sp ∧
    t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
    t.readReg64 .x0 = s.readReg64 (.gpr 28) + 13096 ∧
    t.readReg64 .x1 = s.readReg64 .x19 + 32 ∧
    t.readReg64 .x2 = s.readReg64 (.gpr 23) ∧
    t.readReg64 .x3 = s.readReg64 (.gpr 28) + 11016 ∧
    t.readReg64 .x4 = s.readReg64 (.gpr 28) + 13064 := by
  rw [deriveArgs,run_cons,imm,run_cons,add_offset,run_cons,address_effect,run_cons,move_effect,run_cons,imm,run_cons,add_offset,run_cons,imm,add_offset]
  simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,BitVec.add_assoc]

def signArgs : List Instr :=
  [.moveWide .W64 .MOVZ .x21 1200 0,
   .addSubShift .W64 .ADD .x21 (.gpr 28) .x21 .LSL 0,
   address .x0 .x20 0,
   mov .x1 (.gpr 23),
   .moveWide .W64 .MOVZ .x2 13128 0,
   .addSubShift .W64 .ADD .x2 (.gpr 28) .x2 .LSL 0,
   mov .x3 .x19,
   address .x4 .x21 96]

theorem sign_decoded (l : LinkLayout) :
    block l (.args .sign) = signArgs := rfl

theorem prepare_sign (s : State) :
    let t := runDecoded signArgs s
    t.pc = s.pc + 32 ∧
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.sp = s.sp ∧
    t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
    t.readReg64 .x0 = s.readReg64 .x20 ∧
    t.readReg64 .x1 = s.readReg64 (.gpr 23) ∧
    t.readReg64 .x2 = s.readReg64 (.gpr 28) + 13128 ∧
    t.readReg64 .x3 = s.readReg64 .x19 ∧
    t.readReg64 .x4 = s.readReg64 (.gpr 28) + 1296 ∧
    t.readReg64 .x21 = s.readReg64 (.gpr 28) + 1200 := by
  rw [signArgs,run_cons,imm,run_cons,add_offset,run_cons,address_effect,run_cons,move_effect,run_cons,imm,run_cons,add_offset,run_cons,move_effect,address_effect]
  simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,BitVec.add_assoc]

def copyPointArgs : List Instr :=
  [address .x0 .x21 160,
   .moveWide .W64 .MOVZ .x1 13128 0,
   .addSubShift .W64 .ADD .x1 (.gpr 28) .x1 .LSL 0,
   .moveWide .W64 .MOVZ .x2 33 0]

theorem copy_point_decoded (l : LinkLayout) :
    block l (.args .copyPoint) = copyPointArgs := rfl

theorem prepare_copy_point (s : State) :
    let t := runDecoded copyPointArgs s
    t.pc = s.pc + 16 ∧
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.sp = s.sp ∧
    t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x0 = s.readReg64 .x21 + 160 ∧
    t.readReg64 .x1 = s.readReg64 (.gpr 28) + 13128 ∧
    t.readReg64 .x2 = 33 := by
  rw [copyPointArgs,run_cons,address_effect,run_cons,imm,run_cons,add_offset,imm]
  simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,BitVec.add_assoc]

def installArgs : List Instr :=
  [mov .x0 (.gpr 28),
   mov .x1 .x19,
   address .x2 .x19 72,
   .moveWide .W64 .MOVZ .x3 13064 0,
   .addSubShift .W64 .ADD .x3 (.gpr 28) .x3 .LSL 0,
   .moveWide .W64 .MOVZ .x4 13080 0,
   .addSubShift .W64 .ADD .x4 (.gpr 28) .x4 .LSL 0]

theorem install_decoded (l : LinkLayout) :
    block l (.args .install) = installArgs := rfl

theorem prepare_install (s : State) :
    let t := runDecoded installArgs s
    t.pc = s.pc + 28 ∧
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.sp = s.sp ∧
    t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x0 = s.readReg64 (.gpr 28) ∧
    t.readReg64 .x1 = s.readReg64 .x19 ∧
    t.readReg64 .x2 = s.readReg64 .x19 + 72 ∧
    t.readReg64 .x3 = s.readReg64 (.gpr 28) + 13064 ∧
    t.readReg64 .x4 = s.readReg64 (.gpr 28) + 13080 := by
  rw [installArgs,run_cons,move_effect,run_cons,move_effect,run_cons,address_effect,run_cons,imm,run_cons,add_offset,run_cons,imm,add_offset]
  simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,BitVec.add_assoc]

def copyIdArgs : List Instr :=
  [address .x0 .x21 40,
   address .x1 .x20 72,
   .moveWide .W64 .MOVZ .x2 32 0]

theorem copy_id_decoded (l : LinkLayout) :
    block l (.args .copyId) = copyIdArgs := rfl

theorem prepare_copy_id (s : State) :
    let t := runDecoded copyIdArgs s
    t.pc = s.pc + 12 ∧
    t.status = s.status ∧
    t.mem = s.mem ∧
    t.sp = s.sp ∧
    t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x0 = s.readReg64 .x21 + 40 ∧
    t.readReg64 .x1 = s.readReg64 .x20 + 72 ∧
    t.readReg64 .x2 = 32 := by
  rw [copyIdArgs,run_cons,address_effect,run_cons,address_effect,imm]
  simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,BitVec.add_assoc]

end Discv5.OnWhoareyou.ARM64
