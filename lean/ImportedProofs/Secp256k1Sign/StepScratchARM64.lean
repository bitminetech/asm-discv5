import ImportedProofs.Secp256k1Sign.StepCompareARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

open Discv5.Baseline (Address)

def scratchTest : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset (.gpr 22) 0),
   .moveWide .W64 .MOVZ .x10 1 16,
   .addSubShift .W64 .SUBS .xzr .x9 .x10 .LSL 0,.bCond .CC 616]

theorem scratch_decoded (l : LinkLayout) :
    ((instructions l).drop 13).take 4 = scratchTest := rfl

def scratchSize (s : State) := (s.mem.read64 (s.readReg64 (.gpr 22))).toNat

structure Kept (s t : State) : Prop where
  live : t.status = s.status
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  args : ∀ r : BitVec 5, 19 ≤ r.toNat → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)
  status : t.readReg64 .x0 = s.readReg64 .x0

theorem scratch_effect (s : State) (base : Address) (pc : s.pc = base + 52)
    (read : s.mem.canRead (s.readReg64 (.gpr 22)) 8 = true) :
    let t := runDecoded scratchTest s
    t.pc = base + (if scratchSize s < 65536 then 680 else 68) ∧ Kept s t := by
  have load : runDecoded [.ldr .W64 .X64 false .x9 (.Offset (.gpr 22) 0)] s =
      (s.writeReg64 .x9 (s.mem.read64 (s.readReg64 (.gpr 22) + 0))).advancePC := read_word s 9 22 0 (by decide) (by simpa using read)
  have set (u : State) : runDecoded [.moveWide .W64 .MOVZ .x10 1 16] u =
      (u.writeReg64 .x10 65536).advancePC := rfl
  unfold scratchTest
  rw [run_cons,load,run_cons,set,show runDecoded [.addSubShift .W64 .SUBS .xzr .x9 .x10 .LSL 0,.bCond .CC 616] _ = _ from test_reg _ .below .x9 .x10 616]
  dsimp only
  refine ⟨?_,rfl,rfl,rfl,fun r hr => ?_,?_⟩
  · simp (config := {decide := true}) [tested,Test.taken,State.setPC,State.advancePC,
      State.writeReg64,State.readReg64,RegFile.write,RegFile.read,pc,BitVec.add_assoc,scratchSize]
    split <;> rfl
  · have h9 : r ≠ 9#5 := by bv_omega
    have h10 : r ≠ 10#5 := by bv_omega
    simp [tested,State.setPState,State.setPC,State.advancePC,State.writeReg64,State.readReg64,
      RegFile.write,RegFile.read,h9,h10]
  · rfl

end Discv5.Step.ARM64
