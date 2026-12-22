import ImportedProofs.Secp256k1Sign.StepGateARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

def remainingCode : List Instr :=
  [.addSubShift .W64 .SUB .x9 (.gpr 25) (.gpr 24) .LSL 0,
   .addSubImm .W64 .SUBS .xzr .x9 16 false,.bCond .CC 572]

def sizeCode : List Instr :=
  [.ldr .W64 .X64 false .x10 (.Offset (.gpr 24) 0),
   .addSubImm .W64 .SUBS .xzr .x10 16 false,.bCond .CC 560]

def alignCode : List Instr := [.logicalImm .W64 .ANDS .xzr .x10 7,.bCond .NE 552]
def boundCode : List Instr :=
  [.addSubShift .W64 .SUBS .xzr .x10 .x9 .LSL 0,.bCond .HI 544]
def kindCode : List Instr := [.ldr .W64 .X64 false .x11 (.Offset (.gpr 24) 8)]

theorem header_decoded (l : LinkLayout) :
    ((instructions l).drop 25).take 11 = remainingCode ++ sizeCode ++ alignCode ++ boundCode ++ kindCode :=
  rfl

def remaining (s : State) := limit s - position s

theorem remaining_effect (s : State) (base : Word) (pc : s.pc = base+100) :
    let t := runDecoded remainingCode s
    t.pc = base + (if remaining s < 16 then 680 else 112) ∧
    t.readReg64 .x9 = remaining s ∧ Kept s t := by
  have sub : runDecoded [.addSubShift .W64 .SUB .x9 (.gpr 25) (.gpr 24) .LSL 0] s =
      (s.writeReg64 .x9 (remaining s)).advancePC := by
    simp [runDecoded,execInstWithSvc,execAddSubShift,shiftVal,shift64,evalAddSub,State.readReg,
      State.writeReg,addWithCarry64_sub,remaining,limit,position]
  unfold remainingCode
  rw [run_cons,sub,show runDecoded [.addSubImm .W64 .SUBS .xzr .x9 16 false,.bCond .CC 572] _ = _
    from test_imm _ .below .x9 16 572]
  dsimp only
  refine ⟨?_,rfl,rfl,rfl,rfl,fun r hr => ?_,rfl⟩
  · simp (config := {decide := true}) [tested,Test.taken,State.setPC,State.advancePC,
      State.writeReg64,State.readReg64,RegFile.write,RegFile.read,pc,BitVec.add_assoc,BitVec.lt_def]
    split <;> rfl
  · have h9 : r ≠ 9#5 := by bv_omega
    simp [tested,State.setPState,State.setPC,State.advancePC,State.writeReg64,State.readReg64,
      RegFile.write,RegFile.read,h9]

def sizeWord (s : State) := s.mem.read64 (position s)

theorem size_effect (s : State) (base : Word) (pc : s.pc = base+112)
    (read : s.mem.canRead (position s) 8 = true) :
    let t := runDecoded sizeCode s
    t.pc = base + (if sizeWord s < 16 then 680 else 124) ∧
    t.readReg64 .x10 = sizeWord s ∧ t.readReg64 .x9 = s.readReg64 .x9 ∧ Kept s t := by
  have ldr : runDecoded [.ldr .W64 .X64 false .x10 (.Offset (.gpr 24) 0)] s =
      (s.writeReg64 .x10 (sizeWord s)).advancePC := by
    simpa [Reg.x10,sizeWord,position] using read_word s 10 24 0 (by decide) (by simpa [position] using read)
  unfold sizeCode
  rw [run_cons,ldr,show runDecoded [.addSubImm .W64 .SUBS .xzr .x10 16 false,.bCond .CC 560] _ = _
    from test_imm _ .below .x10 16 560]
  dsimp only
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,fun r hr => ?_,rfl⟩
  · simp (config := {decide := true}) [tested,Test.taken,State.setPC,State.advancePC,
      State.writeReg64,State.readReg64,RegFile.write,RegFile.read,pc,BitVec.add_assoc,BitVec.lt_def]
    split <;> rfl
  · have h10 : r ≠ 10#5 := by bv_omega
    simp [tested,State.setPState,State.setPC,State.advancePC,State.writeReg64,State.readReg64,
      RegFile.write,RegFile.read,h10]

end Discv5.Step.ARM64
