import ImportedProofs.Secp256k1Sign.StepRouteFetchRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def argCode (r : Route) : List Operation := if r = .query then queryCode.map ordinary else []

def handlerPC (r : Route) := match r.callee with
  | some edge => site edge
  | none => 444

theorem arg_fragment (l : LinkLayout) {s : CPU} {base : Word} (r : Route)
    (pc : s.pc = base + BitVec.ofNat 64 (routePC r)) :
    Fragment l base s (argCode r) := by
  by_cases q : r = .query
  · subst r
    exact .atIndex l 157 494 _ rfl trivial pc
  · rw [argCode,if_neg q];exact .empty

theorem arg_effect (s : CPU) (base : Word) (r : Route)
    (pc : s.pc = base + BitVec.ofNat 64 (routePC r)) :
    let t := execute (argCode r) s
    t.pc = base + BitVec.ofNat 64 (handlerPC r) ∧
    t.reg 11 = (if r = .query then s.reg 25+16 else s.reg 11) ∧
    t.reg 10 = s.reg 10 ∧ Kept s t := by
  by_cases q : r = .query
  · subst r
    change (let t := queryCode.foldl (fun u i => i.step u) s
            t.pc = _ ∧ t.reg 11 = _ ∧ t.reg 10 = _ ∧ Kept s t)
    simp [queryCode,Instruction.step,CPU.advance,CPU.put,CPU.reg,pc,BitVec.add_assoc]
    refine ⟨rfl,rfl,by simp [CPU.reg],by simp [CPU.reg],fun j hj => ?_⟩
    simp [CPU.reg,Vector.getElem_set]
    split_ifs <;> first | rfl | omega
  · rw [argCode,if_neg q]
    have dest : routePC r = handlerPC r := by cases r <;> first | rfl | contradiction
    rw [dest] at pc
    exact ⟨pc,(if_neg q).symm,rfl,⟨rfl,rfl,rfl,fun _ _ => rfl⟩⟩

end Discv5.Step.RISCV64
