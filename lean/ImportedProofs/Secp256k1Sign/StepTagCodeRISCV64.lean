import ImportedProofs.Secp256k1Sign.StepAdvanceRISCV64
import ImportedProofs.Secp256k1Sign.StepTag

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

def tagOffset : Option Tag → Nat
  | some .datagram => 110
  | some .addNode => 162
  | some .lookup => 188
  | some .endpoint => 204
  | some .entry => 246
  | some .opened => 314
  | none => 330

def tagDelta (t : Tag) : Word := BitVec.ofNat 64 (tagOffset t.next - (tagOffset (some t) + 2))

def bodyOffset : Option Tag → Nat
  | some t => tagOffset (some t) + 6
  | none => 330

def tagIndex : Tag → Nat
  | .datagram => 40
  | .addNode => 55
  | .lookup => 63
  | .endpoint => 68
  | .entry => 81
  | .opened => 101

def tagCode (t : Tag) : List Instruction :=
  [⟨.addi 17 0 t.value,2⟩,⟨.branch .ne 7 17 (tagDelta t),4⟩]

theorem tag_decoded (l : LinkLayout) (t : Tag) :
    let code := ((sites l).drop (tagIndex t)).take 2
    code.map (fun i => (i.offset,aesInstruction (i.encoding.width,i.instr))) =
      [tagOffset (some t),tagOffset (some t)+2].zip (tagCode t |>.map (some ∘ ordinary)) := by
  cases l <;> cases t <;> decide +kernel

theorem test_effect (s : CPU) (base : Word) (t : Tag)
    (pc : s.pc = base + BitVec.ofNat 64 (tagOffset (some t))) :
    let u := execute ((tagCode t).map ordinary) s
    u.pc = base + BitVec.ofNat 64
      (if s.reg 7 = t.value then bodyOffset (some t) else tagOffset t.next) ∧
    u.reg 6 = s.reg 6 ∧ u.reg 7 = s.reg 7 ∧ u.reg 10 = s.reg 10 ∧ Kept s u := by
  change (let u := (tagCode t).foldl (fun v i => i.step v) s
          u.pc = _ ∧ u.reg 6 = _ ∧ u.reg 7 = _ ∧ u.reg 10 = _ ∧ Kept s u)
  simp (config := {decide := true}) [tagCode,Instruction.step,Branch.taken,
    CPU.advance,CPU.reg,CPU.put,pc,BitVec.add_assoc]
  split <;> simp_all
  all_goals
    refine ⟨by cases t <;> rfl,rfl,by simp [CPU.reg],by simp [CPU.reg],fun r hr => ?_⟩
    simp [CPU.reg,Vector.getElem_set]
    split_ifs <;> first | rfl | omega

end Discv5.Step.RISCV64
