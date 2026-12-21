import ImportedProofs.Secp256k1Sign.InitOpenARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)

set_option maxRecDepth 28000
set_option maxHeartbeats 1600000

structure Ready (s t : State) (size : BitVec 64) : Prop where
  pc : t.pc = s.pc + size
  live : t.status = s.status
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  config : t.readReg64 .x19 = s.readReg64 .x19
  stage : t.readReg64 .x20 = s.readReg64 .x20
  output : t.readReg64 .x21 = s.readReg64 .x21

private theorem imm (s : State) (r : Reg) (v : BitVec 16) :
    runDecoded [.moveWide .W64 .MOVZ r v 0] s =
      (s.writeReg64 r (v.zeroExtend 64)).advancePC := by
  simp [runDecoded,execInstWithSvc,execMoveWide,State.writeReg]

private theorem adr (s : State) (r : Reg) (v : BitVec 64) :
    runDecoded [.adr false r v] s =
      (s.writeReg64 r (s.pc + v)).advancePC := rfl

theorem key_args (s : State) :
    let t := runDecoded keyArgs s
    Ready s t 8 ∧
    t.readReg64 .x0 = s.readReg64 .x19 ∧
    t.readReg64 .x1 = s.readReg64 .x20 + 32 := by
  rw [keyArgs,run_cons,move_effect,address_effect]
  refine ⟨⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,?_⟩
  all_goals simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,BitVec.add_assoc]

theorem copy_args (s : State) :
    let t := runDecoded copyArgs s
    Ready s t 12 ∧
    t.readReg64 .x0 = s.readReg64 .x20 ∧
    t.readReg64 .x1 = s.readReg64 .x19 ∧
    t.readReg64 .x2 = 32 := by
  rw [copyArgs,run_cons,move_effect,run_cons,move_effect,imm]
  refine ⟨⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,BitVec.add_assoc]

theorem decompress_args (s : State) :
    let t := runDecoded decompressArgs s
    Ready s t 4 ∧
    t.readReg64 .x0 = s.readReg64 .x0 ∧
    t.readReg64 .x1 = s.sp := by
  rw [decompressArgs,address_effect]
  refine ⟨⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,?_⟩
  all_goals simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write]

theorem hash_args (s : State) :
    let t := runDecoded hashArgs s
    Ready s t 16 ∧
    t.readReg64 .x0 = s.sp ∧
    t.readReg64 .x1 = 64 ∧
    t.readReg64 .x2 = s.readReg64 .x20 + 72 ∧
    t.readReg64 .x3 = 1 := by
  rw [hashArgs,run_cons,address_effect,run_cons,imm,run_cons,address_effect,imm]
  refine ⟨⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,BitVec.add_assoc]

theorem identity_args (s : State) :
    let t := runDecoded identityArgs s
    Ready s t 20 ∧
    t.readReg64 .x0 = s.readReg64 .x20 ∧
    t.readReg64 .x1 = s.pc - 3968 ∧
    t.readReg64 .x2 = 2 ∧
    t.readReg64 .x3 = s.pc - 3966 ∧
    t.readReg64 .x4 = 2 := by
  rw [identityArgs,run_cons,move_effect,run_cons,adr,run_cons,imm,run_cons,adr,imm]
  refine ⟨⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,?_,rfl,?_,rfl⟩
  · change s.pc + 4 + 4 + 4 + 4 + 4 = _
    simp [BitVec.add_assoc]
  · change s.pc + 4 + (-3972) = _
    bv_omega
  · change s.pc + 4 + 4 + 4 + (-3978) = _
    bv_omega

theorem public_args (s : State) :
    let t := runDecoded publicArgs s
    Ready s t 20 ∧
    t.readReg64 .x0 = s.readReg64 .x20 ∧
    t.readReg64 .x1 = s.pc - 3968 ∧
    t.readReg64 .x2 = 9 ∧
    t.readReg64 .x3 = s.readReg64 .x20 + 32 ∧
    t.readReg64 .x4 = 33 := by
  rw [publicArgs,run_cons,move_effect,run_cons,adr,run_cons,imm,run_cons,address_effect,imm]
  refine ⟨⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,?_,rfl,rfl,rfl⟩
  · change s.pc + 4 + 4 + 4 + 4 + 4 = _
    simp [BitVec.add_assoc]
  · change s.pc + 4 + (-3972) = _
    bv_omega

theorem endpoint_args (s : State) :
    let t := runDecoded endpointArgs s
    Ready s t 8 ∧
    t.readReg64 .x0 = s.readReg64 .x20 ∧
    t.readReg64 .x1 = s.readReg64 .x19 + 80 := by
  rw [endpointArgs,run_cons,move_effect,address_effect]
  refine ⟨⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,?_⟩
  all_goals simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,BitVec.add_assoc]

theorem build_args (s : State) :
    let t := runDecoded buildArgs s
    Ready s t 4 ∧
    t.readReg64 .x0 = s.readReg64 .x20 := by
  rw [buildArgs,move_effect]
  refine ⟨⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  all_goals simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write]

theorem publish_args (s : State) :
    let t := runDecoded publishArgs s
    Ready s t 12 ∧
    t.readReg64 .x0 = s.readReg64 .x21 ∧
    t.readReg64 .x1 = s.readReg64 .x20 ∧
    t.readReg64 .x2 = 2096 := by
  rw [publishArgs,run_cons,move_effect,run_cons,move_effect,imm]
  refine ⟨⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,BitVec.add_assoc]

theorem clear_args (s : State) :
    let t := runDecoded clearArgs s
    Ready s t 8 ∧
    t.readReg64 .x0 = s.readReg64 .x0 ∧
    t.readReg64 .x1 = 243296 := by
  simp only [clearArgs,runDecoded,execInstWithSvc,execMoveWide,State.writeReg,State.readReg]
  refine ⟨⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,?_⟩
  all_goals simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,BitVec.add_assoc]

end Discv5.Init.ARM64
