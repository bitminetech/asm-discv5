import Proofs.Discv5IDVerifyRISCV64Entry
import Proofs.Discv5IDVerifyRISCV64Call

namespace Discv5.IDVerify.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)

def Edge.arguments (edge : Edge) (layout : LinkLayout) : List Site :=
  match edge with
  | .domain => ((sites layout).drop 20).take 4
  | .challenge => ((sites layout).drop 25).take 2
  | .ephemeral => ((sites layout).drop 28).take 2
  | .destination => ((sites layout).drop 31).take 2
  | .digest => ((sites layout).drop 34).take 4
  | .verify => ((sites layout).drop 39).take 4

def Edge.argumentOps : Edge → List Instruction
  | .domain => [⟨.addi 10 2 112, 2⟩, ⟨.auipc 11 0, 4⟩, ⟨.addi 11 11 (-556), 4⟩, ⟨.addi 12 0 27, 2⟩]
  | .challenge => [⟨.add 11 0 19, 2⟩, ⟨.addi 12 0 63, 4⟩]
  | .ephemeral => [⟨.add 11 0 20, 2⟩, ⟨.addi 12 0 33, 4⟩]
  | .destination => [⟨.add 11 0 21, 2⟩, ⟨.addi 12 0 32, 4⟩]
  | .digest => [⟨.addi 10 2 112, 2⟩, ⟨.addi 11 0 155, 4⟩, ⟨.addi 12 2 272, 2⟩, ⟨.addi 13 0 0, 2⟩]
  | .verify => [⟨.add 10 0 9, 2⟩, ⟨.addi 11 2 272, 2⟩, ⟨.addi 12 18 96, 4⟩, ⟨.add 13 0 22, 2⟩]

theorem Edge.argument_ops (edge : Edge) (layout : LinkLayout) :
    (edge.arguments layout).map projectSite = edge.argumentOps.map some := by
  cases layout <;> cases edge <;> decide +kernel

def Edge.prepare (edge : Edge) (s : CPU) : CPU :=
  edge.argumentOps.foldl (fun state op => op.step state) s

def Edge.argumentValues (edge : Edge) (s : CPU) : Addr × Addr × Addr × Addr :=
  match edge with
  | .domain => (s.reg 2 + 112, s.pc - 554, 27, s.reg 13)
  | .challenge => (s.reg 10, s.reg 19, 63, s.reg 13)
  | .ephemeral => (s.reg 10, s.reg 20, 33, s.reg 13)
  | .destination => (s.reg 10, s.reg 21, 32, s.reg 13)
  | .digest => (s.reg 2 + 112, 155, s.reg 2 + 272, 0)
  | .verify => (s.reg 9, s.reg 2 + 272, s.reg 18 + 96, s.reg 22)

theorem Edge.arguments_effect (edge : Edge) (s : CPU) :
    let t := edge.prepare s
    (t.reg 10, t.reg 11, t.reg 12, t.reg 13) = edge.argumentValues s ∧
      (∀ r, r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 13 → t.reg r = s.reg r) ∧ t.mem = s.mem := by
  cases edge <;> simp (config := {decide := true})
    [Edge.prepare, Edge.argumentOps, Edge.argumentValues, Instruction.step, CPU.advance, CPU.put,
      CPU.reg, BitVec.add_assoc, BitVec.sub_eq_add_neg]
  all_goals
    intro r h10 h11 h12 h13
    have different (i : Reg) (h : r ≠ i) : i.toNat ≠ r.toNat :=
      fun equal => h (BitVec.eq_of_toNat_eq equal.symm)
    have n10 : 10 ≠ r.toNat := different 10 h10
    have n11 : 11 ≠ r.toNat := different 11 h11
    have n12 : 12 ≠ r.toNat := different 12 h12
    have n13 : 13 ≠ r.toNat := different 13 h13
    simp [n10, n11, n12, n13]

end Discv5.IDVerify.RISCV64
