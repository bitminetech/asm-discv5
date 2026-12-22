import ImportedProofs.Secp256k1Sign.StepAdvanceARM64
import ImportedProofs.Secp256k1Sign.StepTag

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

def tagOffset : Option Tag → Nat
  | some .datagram => 144
  | some .addNode => 208
  | some .lookup => 244
  | some .endpoint => 264
  | some .entry => 316
  | some .opened => 400
  | none => 420

def tagDelta (t : Tag) : Word := BitVec.ofNat 64 (tagOffset t.next - (tagOffset (some t) + 4))

def bodyOffset : Option Tag → Nat
  | some t => tagOffset (some t) + 8
  | none => 420

def tagCode (t : Tag) : List Instr :=
  [.addSubImm .W64 .SUBS .xzr .x11 (t.value.setWidth 12) false,.bCond .NE (tagDelta t)]

theorem tag_decoded (l : LinkLayout) (t : Tag) :
    ((instructions l).drop (tagOffset (some t) / 4)).take 2 = tagCode t := by
  cases t <;> rfl

theorem test_effect (s : State) (base : Word) (t : Tag)
    (pc : s.pc = base + BitVec.ofNat 64 (tagOffset (some t))) :
    let u := runDecoded (tagCode t) s
    u.pc = base + BitVec.ofNat 64
      (if s.readReg64 .x11 = t.value then bodyOffset (some t) else tagOffset t.next) ∧
    u.regs = s.regs ∧ u.sp = s.sp ∧ u.status = s.status ∧ u.mem = s.mem := by
  have test : runDecoded (tagCode t) s =
      tested s .different (s.readReg64 .x11) t.value (tagDelta t) := by
    have le : (t.value.setWidth 12).zeroExtend 64 = t.value := by cases t <;> rfl
    have h := test_imm s .different .x11 (t.value.setWidth 12) (tagDelta t)
    rw [le] at h
    exact h
  rw [test]
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  simp only [tested,Test.taken,decide_eq_true_eq,State.setPC,pc,BitVec.add_assoc]
  by_cases h : s.readReg64 .x11 = t.value
  · rw [if_pos h,if_neg (not_not.mpr h)]
    cases t <;> rfl
  · rw [if_neg h,if_pos h]
    cases t <;> rfl

end Discv5.Step.ARM64
