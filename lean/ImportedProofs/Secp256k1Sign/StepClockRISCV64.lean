import ImportedProofs.Secp256k1Sign.StepClockCodeRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def sample (s : CPU) := s.mem.read64 (s.reg 18)
def prior (s : CPU) := s.mem.read64 (s.reg 9 + 152)
def now (s : CPU) := if prior s ≤ sample s then sample s else prior s

def timeOps (s : CPU) :=
  clockTest.map ordinary ++ if prior s ≤ sample s then [] else [ordinary restorePrior]

theorem sample_effect (s : CPU) (base : Word) (pc : s.pc = base+386) :
    let t := execute (clockTest.map ordinary) s
    t.pc = base + (if prior s ≤ sample s then 400 else 398) ∧
    t.reg 5 = sample s ∧ t.reg 6 = prior s ∧ Kept s t := by
  change (let t := clockTest.foldl (fun u i => i.step u) s
          t.pc = _ ∧ t.reg 5 = _ ∧ t.reg 6 = _ ∧ Kept s t)
  simp (config := {decide := true}) [clockTest,sample,prior,Instruction.step,Branch.taken,
    Width.load,CPU.advance,CPU.reg,CPU.put,pc,BitVec.add_assoc,BitVec.ult,BitVec.le_def]
  split <;> simp_all
  all_goals
    constructor
    · rfl
    · simp [CPU.reg]
    · simp [CPU.reg]
    · intro r hr
      simp [CPU.reg,Vector.getElem_set]
      split_ifs <;> first | rfl | omega

theorem time_effect (s : CPU) (base : Word) (pc : s.pc = base+386) :
    let t := execute (timeOps s) s
    t.pc = base+400 ∧ t.reg 5 = now s ∧ Kept s t := by
  obtain ⟨ip,sampled,old,k⟩ := sample_effect s base pc
  rw [timeOps,run_append,now]
  by_cases ok : prior s ≤ sample s
  · rw [if_pos ok,if_pos ok]
    rw [if_pos ok] at ip
    exact ⟨ip,sampled,k⟩
  · rw [if_neg ok,if_neg ok]
    rw [if_neg ok] at ip
    let u := execute (clockTest.map ordinary) s
    change (restorePrior.step u).pc = _ ∧ (restorePrior.step u).reg 5 = _ ∧ Kept s (restorePrior.step u)
    change u.pc = _ at ip
    refine ⟨?_,?_,k.trans ?_⟩
    · change u.pc + 2 = _
      rw [ip,BitVec.add_assoc]
      rfl
    · change u.reg 6 = _ at old
      simpa [restorePrior,Instruction.step,CPU.advance,CPU.reg,CPU.put] using old
    · change Kept u (restorePrior.step u)
      constructor
      · rfl
      · simp [restorePrior,Instruction.step,CPU.advance,CPU.reg,CPU.put]
      · simp [restorePrior,Instruction.step,CPU.advance,CPU.reg,CPU.put]
      · intro r hr
        simp [restorePrior,Instruction.step,CPU.advance,CPU.reg,CPU.put,Vector.getElem_set]
        split_ifs <;> first | rfl | omega

end Discv5.Step.RISCV64
