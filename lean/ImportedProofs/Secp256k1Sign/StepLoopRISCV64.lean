import ImportedProofs.Secp256k1Sign.StepQueueFetchRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def loopCode : List Instruction := [⟨.branch .geu 22 23 72,4⟩]

theorem loop_fragment (l : LinkLayout) {s : CPU} {base : Word} (pc : s.pc = base+444) :
    Fragment l base s (loopCode.map ordinary) :=
  .atIndex l 140 444 _ rfl trivial pc

theorem loop_effect (s : CPU) (base : Word) (pc : s.pc = base+444) :
    let t := execute (loopCode.map ordinary) s
    t.pc = base + (if s.reg 23 ≤ s.reg 22 then 516 else 448) ∧ Kept s t := by
  change (let t := loopCode.foldl (fun u i => i.step u) s
          t.pc = _ ∧ Kept s t)
  simp (config := {decide := true}) [loopCode,Instruction.step,Branch.taken,
    CPU.advance,pc,BitVec.add_assoc,BitVec.ult,BitVec.le_def]
  split <;> simp_all
  all_goals exact ⟨rfl,rfl,rfl,fun _ _ => rfl⟩

end Discv5.Step.RISCV64
