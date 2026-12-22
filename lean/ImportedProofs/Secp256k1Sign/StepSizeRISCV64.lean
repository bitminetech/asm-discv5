import ImportedProofs.Secp256k1Sign.StepSelectRISCV64
import ImportedProofs.Secp256k1Sign.StepMinimum

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def liWidth : Tag → Nat
  | .addNode => 2
  | _ => 4
def fieldOffset (t : Tag) := bodyOffset (some t) + liWidth t + 4
def shortDelta (t : Tag) : Word := BitVec.ofNat 64 (530 - (bodyOffset (some t)+liWidth t))

def minimumCode (t : Tag) : List Instruction :=
  [⟨.addi 17 0 (BitVec.ofNat 64 t.minimum),liWidth t⟩,⟨.branch .ltu 6 17 (shortDelta t),4⟩]

theorem minimum_decoded (l : LinkLayout) (t : Tag) :
    let code := ((sites l).drop (tagIndex t+2)).take 2
    code.map (fun i => (i.offset,aesInstruction (i.encoding.width,i.instr))) =
      [bodyOffset (some t),bodyOffset (some t)+liWidth t].zip (minimumCode t |>.map (some ∘ ordinary)) := by
  cases l <;> cases t <;> decide +kernel

theorem minimum_effect (s : CPU) (base : Word) (t : Tag)
    (pc : s.pc = base + BitVec.ofNat 64 (bodyOffset (some t))) :
    let u := execute ((minimumCode t).map ordinary) s
    u.pc = base + BitVec.ofNat 64 (if (s.reg 6).toNat < t.minimum then 530 else fieldOffset t) ∧
    u.reg 6 = s.reg 6 ∧ u.reg 10 = s.reg 10 ∧ Kept s u := by
  change (let u := (minimumCode t).foldl (fun v i => i.step v) s
          u.pc = _ ∧ u.reg 6 = _ ∧ u.reg 10 = _ ∧ Kept s u)
  have small : t.minimum < 18446744073709551616 := by have := minimum_fits t; omega
  simp (config := {decide := true}) [minimumCode,Instruction.step,Branch.taken,BitVec.ult,
    CPU.advance,CPU.reg,CPU.put,pc,BitVec.add_assoc,Nat.mod_eq_of_lt small]
  split <;> simp_all
  all_goals
    refine ⟨by cases t <;> rfl,rfl,by simp [CPU.reg],by simp [CPU.reg],fun r hr => ?_⟩
    simp [CPU.reg,Vector.getElem_set]
    split_ifs <;> first | rfl | omega

end Discv5.Step.RISCV64
