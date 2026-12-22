import ImportedProofs.Secp256k1Sign.StepSelectARM64
import ImportedProofs.Secp256k1Sign.StepMinimum

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

def fieldOffset (t : Tag) := bodyOffset (some t) + 8
def shortDelta (t : Tag) : Word := BitVec.ofNat 64 (680 - (bodyOffset (some t)+4))

def minimumCode (t : Tag) : List Instr :=
  [.addSubImm .W64 .SUBS .xzr .x10 (BitVec.ofNat 12 t.minimum) false,.bCond .CC (shortDelta t)]

theorem minimum_decoded (l : LinkLayout) (t : Tag) :
    ((instructions l).drop (bodyOffset (some t) / 4)).take 2 = minimumCode t := by
  cases t <;> rfl

theorem minimum_effect (s : State) (base : Word) (t : Tag)
    (pc : s.pc = base + BitVec.ofNat 64 (bodyOffset (some t))) :
    let u := runDecoded (minimumCode t) s
    u.pc = base + BitVec.ofNat 64 (if (s.readReg64 .x10).toNat < t.minimum then 680 else fieldOffset t) ∧
    u.regs = s.regs ∧ u.sp = s.sp ∧ u.status = s.status ∧ u.mem = s.mem := by
  have test : runDecoded (minimumCode t) s =
      tested s .below (s.readReg64 .x10) (BitVec.ofNat 64 t.minimum) (shortDelta t) := by
    have le : (BitVec.ofNat 12 t.minimum).zeroExtend 64 = BitVec.ofNat 64 t.minimum := by cases t <;> rfl
    have h := test_imm s .below .x10 (BitVec.ofNat 12 t.minimum) (shortDelta t)
    rw [le] at h
    exact h
  have small : (BitVec.ofNat 64 t.minimum).toNat = t.minimum := by cases t <;> rfl
  rw [test]
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  simp only [tested,Test.taken,decide_eq_true_eq,State.setPC,pc,BitVec.add_assoc,small]
  split <;> cases t <;> rfl

end Discv5.Step.ARM64
