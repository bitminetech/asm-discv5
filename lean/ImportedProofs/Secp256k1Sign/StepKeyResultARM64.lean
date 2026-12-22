import ImportedProofs.Secp256k1Sign.StepBodyPathARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

def keyTest : List Instr :=
  [Crypto.X25519.Mul.ARM64.mov .x9 .x0,.moveWide .W64 .MOVZ .x0 3 0,
   .cbz .W64 true .x9 288]
def keyDone : List Instr := [.b 48]

theorem key_decoded (l : LinkLayout) :
    ((instructions l).drop 96).take 4 = keyTest ++ keyDone := rfl

theorem key_test (s : State) (base : Word) (pc : s.pc = base+384) :
    let t := runDecoded keyTest s
    t.pc = base+(if s.readReg64 .x0 = 0 then 396 else 680) ∧
    t.readReg64 .x0 = 3 ∧ Frame s t := by
  have jump (u : State) : runDecoded [.cbz .W64 true .x9 288] u =
      if u.readReg64 .x9 == 0 then u.advancePC else u.setPC (u.pc+288) := by
    simp [runDecoded,execInstWithSvc,State.readReg]
  unfold keyTest
  rw [run_cons,show runDecoded [Crypto.X25519.Mul.ARM64.mov .x9 .x0] _ = _
    from move_effect _ 9 0,run_cons,move_imm,jump]
  dsimp only
  split
  all_goals
    refine ⟨?_,rfl,rfl,rfl,rfl,fun r hr => ?_⟩
    · simp_all [State.advancePC,State.setPC,State.readReg64,State.writeReg64,
        RegFile.read,RegFile.write,BitVec.add_assoc]
    · have h9 : r ≠ 9#5 := by bv_omega
      have h0 : r ≠ 0#5 := by bv_omega
      simp [State.setPC,State.advancePC,State.writeReg64,State.readReg64,
        RegFile.write,RegFile.read,h9,h0]

def keyPath (result : Word) :=
  if result = 0 then keyTest ++ keyDone else keyTest

theorem key_path (s : State) (base : Word) (pc : s.pc = base+384) :
    let t := runDecoded (keyPath (s.readReg64 .x0)) s
    t.pc = base+(if s.readReg64 .x0 == 0 then 444 else 680) ∧
    t.readReg64 .x0 = 3 ∧ Frame s t := by
  obtain ⟨p,err,f⟩ := key_test s base pc
  unfold keyPath
  by_cases h : s.readReg64 .x0 = 0
  · rw [if_pos h] at p
    rw [if_pos h,run_append,if_pos (beq_iff_eq.mpr h)]
    refine ⟨?_,err,f.live,f.stack,f.memory,f.args⟩
    change (runDecoded keyTest s).pc + 48 = _
    rw [p,BitVec.add_assoc]; rfl
  · rw [if_neg h] at p
    rw [if_neg h,if_neg (mt beq_iff_eq.mp h)]
    exact ⟨p,err,f⟩

end Discv5.Step.ARM64
