import ImportedProofs.Secp256k1Sign.StepClockCodeARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

open Discv5.Model.Closer.ARM64 (compareFlags compare_carry)

def sample (s : State) := s.mem.read64 (s.readReg64 .x20)
def prior (s : State) := s.mem.read64 (s.readReg64 .x19 + 152)
def now (s : State) := if prior s ≤ sample s then sample s else prior s

theorem later (s : State) :
    let a := s.readReg64 .x9
    let b := s.readReg64 .x10
    let t := (s.setPState (compareFlags a b)).advancePC
    runDecoded [.addSubShift .W64 .SUBS .xzr .x9 .x10 .LSL 0,
      .condSelect .W64 .CSEL .x9 .x9 .x10 .CS] s =
      (t.writeReg64 .x9 (if b ≤ a then a else b)).advancePC := by
  intro a b t
  have cmp : runDecoded [.addSubShift .W64 .SUBS .xzr .x9 .x10 .LSL 0] s = t := by
    change (s.setPState (AddWithCarry64 a (~~~(b <<< 0)) true).2).advancePC = _
    rw [BitVec.shiftLeft_zero]
    rfl
  have select : (if ConditionHolds .CS t.pstate then t.readReg64 .x9 else t.readReg64 .x10) =
      (if b ≤ a then a else b) := by
    change (if (compareFlags a b).c then a else b) = _
    rw [compare_carry]
    simp [BitVec.le_def]
  rw [run_cons,cmp,← select]
  rfl

theorem time_effect (s : State) (base : Word) (pc : s.pc = base+496)
    (tick : s.mem.canRead (s.readReg64 .x20) 8 = true)
    (state : s.mem.canRead (s.readReg64 .x19+152) 8 = true) :
    let t := runDecoded clockTest s
    t.pc = base+512 ∧ t.readReg64 .x9 = now s ∧ Kept s t := by
  have first : runDecoded [.ldr .W64 .X64 false .x9 (.Offset .x20 0)] s =
      (s.writeReg64 .x9 (sample s)).advancePC := by
    simpa [sample,Reg.x9,Reg.x20] using read_word s 9 20 0 (by decide) (by simpa using tick)
  let u := (s.writeReg64 .x9 (sample s)).advancePC
  have second : runDecoded [.ldr .W64 .X64 false .x10 (.Offset .x19 152)] u =
      (u.writeReg64 .x10 (prior s)).advancePC :=
    read_word u 10 19 152 (by decide) state
  rw [clockTest,run_cons,first,run_cons,second,later]
  refine ⟨?_,rfl,rfl,rfl,rfl,fun r hr => ?_,rfl⟩
  · simp [u,State.advancePC,State.setPState,State.writeReg64,pc,BitVec.add_assoc]
  · have h9 : r ≠ 9#5 := by bv_omega
    have h10 : r ≠ 10#5 := by bv_omega
    simp [u,State.advancePC,State.setPState,State.writeReg64,State.readReg64,
      RegFile.write,RegFile.read,h9,h10]

end Discv5.Step.ARM64
