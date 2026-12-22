import ImportedProofs.Secp256k1Sign.StepRoomARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

def gateCode : List Instr :=
  [.moveWide .W64 .MOVZ .x0 3 0,
   .addSubShift .W64 .SUBS .xzr (.gpr 24) (.gpr 25) .LSL 0,.bCond .CS 364]

theorem gate_decoded (l : LinkLayout) : ((instructions l).drop 22).take 3 = gateCode := rfl

def position (s : State) := s.readReg64 (.gpr 24)
def limit (s : State) := s.readReg64 (.gpr 25)

theorem gate_effect (s : State) (base : Word) (pc : s.pc = base+88) :
    let t := runDecoded gateCode s
    t.pc = base + (if limit s ≤ position s then 460 else 100) ∧
    Kept (s.writeReg64 .x0 3) t := by
  unfold gateCode
  rw [run_cons,move_imm,show runDecoded
    [.addSubShift .W64 .SUBS .xzr (.gpr 24) (.gpr 25) .LSL 0,.bCond .CS 364] _ = _
    from test_reg _ .enough (.gpr 24) (.gpr 25) 364]
  dsimp only
  refine ⟨?_,rfl,rfl,rfl,fun _ _ => rfl,rfl⟩
  simp (config := {decide := true}) [tested,Test.taken,State.setPC,State.advancePC,
    position,limit,State.writeReg64,State.readReg64,RegFile.write,RegFile.read,pc,BitVec.add_assoc,
    BitVec.le_def]
  split <;> rfl

end Discv5.Step.ARM64
