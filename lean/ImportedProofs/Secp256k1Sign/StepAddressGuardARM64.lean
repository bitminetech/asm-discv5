import ImportedProofs.Secp256k1Sign.StepPacketGuardARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

theorem nodeFit_effect (s : State) (base : Word) (pc : s.pc = base+224)
    (read : s.mem.canRead (position s+16) 8 = true) :
    let t := runDecoded nodeFit s
    t.pc = base+(if s.readReg64 .x10 - 24 < s.mem.read64 (position s+16) then 680 else 240) ∧
    Guarded s t := by
  have ldr : runDecoded [.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 24) 16)] s =
      (s.writeReg64 (.gpr 12) (s.mem.read64 (position s+16))).advancePC :=
    read_word s 12 24 16 (by decide) read
  have sub (u : State) : runDecoded [.addSubImm .W64 .SUB (.gpr 13) .x10 24 false] u =
      (u.writeReg64 (.gpr 13) (u.readReg64 .x10 - 24)).advancePC := by
    have sub : (AddWithCarry64 (u.readReg64 .x10) (~~~(24#64)) true).1 =
        u.readReg64 .x10 - 24 := addWithCarry64_sub _ _
    exact congrArg (fun w => (u.writeReg64 (.gpr 13) w).advancePC) sub
  unfold nodeFit
  rw [run_cons,ldr,run_cons,sub,show runDecoded [.addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 13) .LSL 0,.bCond .HI 444] _ = _
    from test_reg _ .above (.gpr 12) (.gpr 13) 444]
  dsimp only
  refine ⟨?_,⟨⟨rfl,rfl,rfl,fun r hr => ?_⟩,rfl,rfl⟩⟩
  · simp (config := {decide := true}) [tested,Test.taken,State.setPC,State.readReg64,
      RegFile.read,State.advancePC,State.writeReg64,RegFile.write,position,
      pc,BitVec.add_assoc,BitVec.lt_def]
    split_ifs <;> rfl
  · have h12 : r ≠ 12#5 := by bv_omega
    have h13 : r ≠ 13#5 := by bv_omega
    simp [tested,State.setPState,State.setPC,State.advancePC,State.writeReg64,State.readReg64,
      RegFile.write,RegFile.read,h12,h13]

theorem nodeDone_effect (s : State) (base : Word) (pc : s.pc = base+240) :
    let t := runDecoded nodeDone s
    t.pc = base+444 ∧
    Guarded s t := by
  refine ⟨?_,⟨⟨rfl,rfl,rfl,fun r hr => ?_⟩,rfl,rfl⟩⟩
  · change s.pc + 204 = _
    rw [pc,BitVec.add_assoc]; rfl
  · rfl

theorem endpointV4_effect (s : State) (base : Word) (pc : s.pc = base+280)
    (read : s.mem.canRead (position s+24) 8 = true) :
    let t := runDecoded endpointV4 s
    t.pc = base+(if s.mem.read64 (position s+24) = 4 then 300 else 292) ∧
    t.readReg64 (.gpr 12) = s.mem.read64 (position s+24) ∧ Guarded s t := by
  have ldr : runDecoded [.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 24) 24)] s =
      (s.writeReg64 (.gpr 12) (s.mem.read64 (position s+24))).advancePC :=
    read_word s 12 24 24 (by decide) read
  unfold endpointV4
  rw [run_cons,ldr,show runDecoded [.addSubImm .W64 .SUBS .xzr (.gpr 12) 4 false,.bCond .EQ 12] _ = _
    from test_imm _ .same (.gpr 12) 4 12]
  dsimp only
  refine ⟨?_,rfl,⟨⟨rfl,rfl,rfl,fun r hr => ?_⟩,rfl,rfl⟩⟩
  · simp (config := {decide := true}) [tested,Test.taken,State.setPC,State.readReg64,
      RegFile.read,State.advancePC,State.writeReg64,RegFile.write,position,
      pc,BitVec.add_assoc]
    split_ifs <;> rfl
  · have h12 : r ≠ 12#5 := by bv_omega
    simp [tested,State.setPState,State.setPC,State.advancePC,State.writeReg64,State.readReg64,
      RegFile.write,RegFile.read,h12]

theorem endpointV6_effect (s : State) (base : Word) (pc : s.pc = base+292) :
    let t := runDecoded endpointV6 s
    t.pc = base+(if s.readReg64 (.gpr 12) ≠ 6 then 680 else 300) ∧
    Guarded s t := by
  unfold endpointV6
  rw [show runDecoded [.addSubImm .W64 .SUBS .xzr (.gpr 12) 6 false,.bCond .NE 384] _ = _
    from test_imm _ .different (.gpr 12) 6 384]
  dsimp only
  refine ⟨?_,⟨⟨rfl,rfl,rfl,fun r hr => ?_⟩,rfl,rfl⟩⟩
  · simp (config := {decide := true}) [tested,Test.taken,State.setPC,State.readReg64,
      RegFile.read,
      pc,BitVec.add_assoc]
    split_ifs <;> rfl
  · rfl

theorem portFit_effect (s : State) (base : Word) (pc : s.pc = base+300)
    (read : s.mem.canRead (position s+16) 8 = true) :
    let t := runDecoded portFit s
    t.pc = base+(if 65536 ≤ s.mem.read64 (position s+16) then 680 else 312) ∧
    Guarded s t := by
  have ldr : runDecoded [.ldr .W64 .X64 false (.gpr 12) (.Offset (.gpr 24) 16)] s =
      (s.writeReg64 (.gpr 12) (s.mem.read64 (position s+16))).advancePC :=
    read_word s 12 24 16 (by decide) read
  have port (u : State) : runDecoded [.addSubImm .W64 .SUBS .xzr (.gpr 12) 16 true,.bCond .CS 372] u =
      tested u .enough (u.readReg64 (.gpr 12)) 65536 372 := by
    rw [run_cons]
    exact branch_effect u .enough _ _ _
  unfold portFit
  rw [run_cons,ldr,port]
  dsimp only
  refine ⟨?_,⟨⟨rfl,rfl,rfl,fun r hr => ?_⟩,rfl,rfl⟩⟩
  · simp (config := {decide := true}) [tested,Test.taken,State.setPC,State.readReg64,
      RegFile.read,State.advancePC,State.writeReg64,RegFile.write,position,
      pc,BitVec.add_assoc,BitVec.le_def]
    split_ifs <;> rfl
  · have h12 : r ≠ 12#5 := by bv_omega
    simp [tested,State.setPState,State.setPC,State.advancePC,State.writeReg64,State.readReg64,
      RegFile.write,RegFile.read,h12]

theorem endpointDone_effect (s : State) (base : Word) (pc : s.pc = base+312) :
    let t := runDecoded endpointDone s
    t.pc = base+444 ∧
    Guarded s t := by
  refine ⟨?_,⟨⟨rfl,rfl,rfl,fun r hr => ?_⟩,rfl,rfl⟩⟩
  · change s.pc + 132 = _
    rw [pc,BitVec.add_assoc]; rfl
  · rfl

end Discv5.Step.ARM64
