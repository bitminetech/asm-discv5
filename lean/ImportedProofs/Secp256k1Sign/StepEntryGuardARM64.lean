import ImportedProofs.Secp256k1Sign.StepAddressGuardARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

theorem keyEmpty_effect (s : State) (base : Word) (pc : s.pc = base+332)
    (read : s.mem.canRead (position s+16) 8 = true) :
    let t := runDecoded keyEmpty s
    t.pc = base+(if s.mem.read64 (position s+16) = 0 then 680 else 340) ∧
    t.readReg64 (.gpr 12) = s.mem.read64 (position s+16) ∧ Guarded s t := by
  have ldr : runDecoded [.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 24) 16)] s =
      (s.writeReg64 (.gpr 12) (s.mem.read64 (position s+16))).advancePC :=
    read_word s 12 24 16 (by decide) read
  have jump (u : State) : runDecoded [.cbz .W64 false (.gpr 12) 344] u =
      if u.readReg64 (.gpr 12) == 0 then u.setPC (u.pc+344) else u.advancePC := by
    simp [runDecoded,execInstWithSvc,State.readReg]
  unfold keyEmpty
  rw [run_cons,ldr,jump]
  dsimp only
  split
  all_goals
    refine ⟨?_,rfl,⟨⟨rfl,rfl,rfl,fun r hr => ?_⟩,rfl,rfl⟩⟩
    · simp_all [State.advancePC,State.setPC,State.readReg64,State.writeReg64,
        RegFile.read,RegFile.write,BitVec.add_assoc]
    · have h12 : r ≠ 12#5 := by bv_omega
      simp [State.setPC,State.advancePC,State.writeReg64,State.readReg64,
        RegFile.write,RegFile.read,h12]

theorem keyCap_effect (s : State) (base : Word) (pc : s.pc = base+340) :
    let t := runDecoded keyCap s
    t.pc = base+(if 16 < s.readReg64 (.gpr 12) then 680 else 348) ∧
    t.readReg64 (.gpr 12) = s.readReg64 (.gpr 12) ∧ Guarded s t := by
  unfold keyCap
  rw [show runDecoded [.addSubImm .W64 .SUBS .xzr (.gpr 12) 16 false,.bCond .HI 336] _ = _
    from test_imm _ .above (.gpr 12) 16 336]
  dsimp only
  refine ⟨?_,rfl,⟨⟨rfl,rfl,rfl,fun r hr => ?_⟩,rfl,rfl⟩⟩
  · simp (config := {decide := true}) [tested,Test.taken,State.setPC,State.readReg64,
      RegFile.read,
      pc,BitVec.add_assoc,BitVec.lt_def]
    split_ifs <;> rfl
  · rfl

theorem valueCap_effect (s : State) (base : Word) (pc : s.pc = base+348)
    (read : s.mem.canRead (position s+40) 8 = true) :
    let t := runDecoded valueCap s
    t.pc = base+(if 64 < s.mem.read64 (position s+40) then 680 else 360) ∧
    t.readReg64 (.gpr 13) = s.mem.read64 (position s+40) ∧ t.readReg64 (.gpr 12) = s.readReg64 (.gpr 12) ∧ Guarded s t := by
  have ldr : runDecoded [.ldr .W64 .X64 false (.gpr 13) (.Offset (.gpr 24) 40)] s =
      (s.writeReg64 (.gpr 13) (s.mem.read64 (position s+40))).advancePC :=
    read_word s 13 24 40 (by decide) read
  unfold valueCap
  rw [run_cons,ldr,show runDecoded [.addSubImm .W64 .SUBS .xzr (.gpr 13) 64 false,.bCond .HI 324] _ = _
    from test_imm _ .above (.gpr 13) 64 324]
  dsimp only
  refine ⟨?_,rfl,rfl,⟨⟨rfl,rfl,rfl,fun r hr => ?_⟩,rfl,rfl⟩⟩
  · simp (config := {decide := true}) [tested,Test.taken,State.setPC,State.readReg64,
      RegFile.read,State.advancePC,State.writeReg64,RegFile.write,position,
      pc,BitVec.add_assoc,BitVec.lt_def]
    split_ifs <;> rfl
  · have h13 : r ≠ 13#5 := by bv_omega
    simp [tested,State.setPState,State.setPC,State.advancePC,State.writeReg64,State.readReg64,
      RegFile.write,RegFile.read,h13]

theorem valueFit_effect (s : State) (base : Word) (pc : s.pc = base+360) :
    let t := runDecoded valueFit s
    t.pc = base+(if s.readReg64 .x10 - 48 < s.readReg64 (.gpr 13) then 680 else 372) ∧
    t.readReg64 (.gpr 12) = s.readReg64 (.gpr 12) ∧ Guarded s t := by
  have sub (u : State) : runDecoded [.addSubImm .W64 .SUB (.gpr 14) .x10 48 false] u =
      (u.writeReg64 (.gpr 14) (u.readReg64 .x10 - 48)).advancePC := by
    have sub : (AddWithCarry64 (u.readReg64 .x10) (~~~(48#64)) true).1 =
        u.readReg64 .x10 - 48 := addWithCarry64_sub _ _
    exact congrArg (fun w => (u.writeReg64 (.gpr 14) w).advancePC) sub
  unfold valueFit
  rw [run_cons,sub,show runDecoded [.addSubShift .W64 .SUBS .xzr (.gpr 13) (.gpr 14) .LSL 0,.bCond .HI 312] _ = _
    from test_reg _ .above (.gpr 13) (.gpr 14) 312]
  dsimp only
  refine ⟨?_,rfl,⟨⟨rfl,rfl,rfl,fun r hr => ?_⟩,rfl,rfl⟩⟩
  · simp (config := {decide := true}) [tested,Test.taken,State.setPC,State.readReg64,
      RegFile.read,State.advancePC,State.writeReg64,RegFile.write,
      pc,BitVec.add_assoc,BitVec.lt_def]
    split_ifs <;> rfl
  · have h14 : r ≠ 14#5 := by bv_omega
    simp [tested,State.setPState,State.setPC,State.advancePC,State.writeReg64,State.readReg64,
      RegFile.write,RegFile.read,h14]

theorem keySetup_effect (s : State) (base : Word) (pc : s.pc = base+372) :
    let t := runDecoded keySetup s
    t.pc = base+380 ∧
    t.readReg64 .x0 = position s+24 ∧ t.readReg64 .x1 = s.readReg64 (.gpr 12) ∧ Frame s t := by
  have add : runDecoded [.addSubImm .W64 .ADD .x0 (.gpr 24) 24 false] s =
      (s.writeReg64 .x0 (position s+24)).advancePC := by
    simp [runDecoded,execInstWithSvc,execAddSubImm,evalAddSub,State.readReg,State.writeReg,
      addWithCarry64_add,position]
  unfold keySetup
  rw [run_cons,add,show runDecoded [Crypto.X25519.Mul.ARM64.mov .x1 (.gpr 12)] _ = _ from move_effect _ 1 12]
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,fun r hr => ?_⟩
  · change s.pc + 4 + 4 = _
    rw [pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  · have h0 : r ≠ 0#5 := by bv_omega
    have h1 : r ≠ 1#5 := by bv_omega
    simp [State.advancePC,State.writeReg64,State.readReg64,RegFile.write,RegFile.read,h0,h1]

end Discv5.Step.ARM64
