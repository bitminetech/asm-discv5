import Proofs.Discv5LookupDistancesRISCV64Scalar

namespace Discv5.LookupDistances.RISCV64

open LeanRV64D Discv5.Baseline

def branchOperand (pc target : Nat) : BitVec 13 :=
  BitVec.ofInt 13 ((target : Int) - (pc : Int))

def jumpOperand (pc target : Nat) : BitVec 21 :=
  BitVec.ofInt 21 ((target : Int) - (pc : Int))

def ScalarInstruction.decodedAt (i : ScalarInstruction) (pc : Nat) : instruction :=
  match i with
  | .addImmediate dst src imm => .ITYPE (imm, src.regidx, dst.regidx, .ADDI)
  | .move dst src => .RTYPE (src.regidx, .Regidx 0, dst.regidx, .ADD)
  | .binary dst lhs rhs op => .RTYPE (rhs.regidx, lhs.regidx, dst.regidx, op)
  | .shiftImmediate dst src amount => .SHIFTIOP (amount, src.regidx, dst.regidx, .SLLI)
  | .branch lhs rhs op target => .BTYPE (branchOperand pc target, rhs.regidx, lhs.regidx, op)
  | .jump target => .JAL (jumpOperand pc target, .Regidx 0)

def ScalarInstruction.TargetsInImage (i : ScalarInstruction) (pc : Nat) : Prop :=
  match i with
  | .branch _ _ _ target => target < 140 ∧ target % 2 = 0 ∧
      BitVec.ofNat 64 pc + (branchOperand pc target).signExtend 64 = BitVec.ofNat 64 target
  | .jump target => target < 140 ∧ target % 2 = 0 ∧
      BitVec.ofNat 64 pc + (jumpOperand pc target).signExtend 64 = BitVec.ofNat 64 target
  | .addImmediate dst _ _ | .move dst _ | .binary dst _ _ _ | .shiftImmediate dst _ _ => dst ≠ .zero

theorem selected_site {pc next : Nat} {index : Fin 55} {step : ScalarInstruction}
    (selected : scalarAt pc = some (index, next, step)) :
    (siteAt index).offset = pc ∧ pc + (siteAt index).encoding.width = next ∧
      (siteAt index).scalar = step.decodedAt pc ∧ step.TargetsInImage pc := by
  have present := List.mem_of_find?_eq_some selected
  have matched := List.find?_some
    (p := fun (item : Fin 55 × Nat × ScalarInstruction) => decide ((siteAt item.1).offset = pc)) selected
  have offset : (siteAt index).offset = pc := of_decide_eq_true matched
  refine ⟨offset, ?_⟩
  simp only [scalarSites, List.mem_cons, List.not_mem_nil, or_false] at present
  rw [← offset]
  rcases present with eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
    | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq <;>
    cases eq <;> exact ⟨rfl, rfl, by unfold ScalarInstruction.TargetsInImage; decide +kernel⟩

end Discv5.LookupDistances.RISCV64
