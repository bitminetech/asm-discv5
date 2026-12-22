import ImportedProofs.Secp256k1Sign.StepSimpleARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

def shellLow : List Instr :=
  [.addSubImm .W64 .SUBS .xzr .x11 7 false,.bCond .CC 256]

theorem shell_low (s : State) (base : Word) (pc : s.pc = base+420) :
    let u := runDecoded shellLow s
    u.pc = base + (if s.readReg64 .x11 < 7 then 680 else 428) ∧
    u.regs = s.regs ∧ u.sp = s.sp ∧ u.status = s.status ∧ u.mem = s.mem := by
  have reduce : runDecoded shellLow s = _ :=
    test_imm s .below .x11 7 256
  rw [reduce]
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  simp [tested,Test.taken,State.setPC,pc,BitVec.lt_def]
  split <;> rw [BitVec.add_assoc] <;> rfl

def shellHigh : List Instr :=
  [.addSubImm .W64 .SUBS .xzr .x11 8 false,.bCond .HI 248]

theorem shell_high (s : State) (base : Word) (pc : s.pc = base+428) :
    let u := runDecoded shellHigh s
    u.pc = base + (if 8 < s.readReg64 .x11 then 680 else 436) ∧
    u.regs = s.regs ∧ u.sp = s.sp ∧ u.status = s.status ∧ u.mem = s.mem := by
  have reduce : runDecoded shellHigh s = _ :=
    test_imm s .above .x11 8 248
  rw [reduce]
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  simp [tested,Test.taken,State.setPC,pc,BitVec.lt_def]
  split <;> rw [BitVec.add_assoc] <;> rfl

def shellSize : List Instr :=
  [.addSubImm .W64 .SUBS .xzr .x10 24 false,.bCond .CC 240]

theorem shell_size (s : State) (base : Word) (pc : s.pc = base+436) :
    let u := runDecoded shellSize s
    u.pc = base + (if s.readReg64 .x10 < 24 then 680 else 444) ∧
    u.regs = s.regs ∧ u.sp = s.sp ∧ u.status = s.status ∧ u.mem = s.mem := by
  have reduce : runDecoded shellSize s = _ :=
    test_imm s .below .x10 24 240
  rw [reduce]
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  simp [tested,Test.taken,State.setPC,pc,BitVec.lt_def]
  split <;> rw [BitVec.add_assoc] <;> rfl

theorem shell_decoded (l : LinkLayout) :
    ((instructions l).drop 105).take 6 = shellLow ++ shellHigh ++ shellSize := rfl

end Discv5.Step.ARM64
