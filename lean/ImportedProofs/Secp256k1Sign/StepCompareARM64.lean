import ImportedProofs.Secp256k1Sign.StepOpenARM64
import Proofs.Discv5CloserARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

open Discv5.Model.Closer.ARM64 (compareFlags compare_zero compare_carry)
open Discv5.Baseline (Address)

inductive Test where
  | below | enough | same | different | above

def Test.code : Test → CondCode
  | .below => .CC
  | .enough => .CS
  | .same => .EQ
  | .different => .NE
  | .above => .HI

def Test.taken (k : Test) (a b : Address) : Bool :=
  match k with
  | .below => decide (a.toNat < b.toNat)
  | .enough => decide (b.toNat ≤ a.toNat)
  | .same => decide (a = b)
  | .different => decide (a ≠ b)
  | .above => decide (b.toNat < a.toNat)

theorem Test.flags (k : Test) (a b : Address) :
    ConditionHolds k.code (compareFlags a b) = k.taken a b := by
  cases k
  · change (!(compareFlags a b).c) = _
    rw [compare_carry]
    apply Bool.eq_iff_iff.mpr
    simp only [taken,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,Nat.not_le]
  · exact compare_carry a b
  · exact compare_zero a b
  · change (!(compareFlags a b).z) = _
    rw [compare_zero]
    simp [taken]
  · change ((compareFlags a b).c && !(compareFlags a b).z) = _
    rw [compare_carry,compare_zero]
    apply Bool.eq_iff_iff.mpr
    simp only [taken,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
    bv_omega

def tested (s : State) (k : Test) (a b jump : Address) :=
  (s.setPState (compareFlags a b)).setPC (s.pc + (if k.taken a b then 4 + jump else 8))

theorem branch_effect (s : State) (k : Test) (a b jump : Address) :
    runDecoded [.bCond k.code jump] (s.setPState (compareFlags a b)).advancePC =
      tested s k a b jump := by
  let t := s.setPState (compareFlags a b)
  change (if ConditionHolds k.code (compareFlags a b) then
    t.setPC (s.pc + 4 + jump) else t.setPC (s.pc + 4 + 4)) = _
  rw [Test.flags]
  simp only [tested,BitVec.add_assoc,t]
  split <;> rfl

theorem test_imm (s : State) (k : Test) (r : Reg) (n : BitVec 12) (jump : Address) :
    runDecoded [.addSubImm .W64 .SUBS .xzr r n false,.bCond k.code jump] s =
      tested s k (s.readReg64 r) (n.zeroExtend 64) jump := by
  rw [run_cons]
  exact branch_effect s k _ _ _

theorem test_reg (s : State) (k : Test) (r q : Reg) (jump : Address) :
    runDecoded [.addSubShift .W64 .SUBS .xzr r q .LSL 0,.bCond k.code jump] s =
      tested s k (s.readReg64 r) (s.readReg64 q) jump := by
  have cmp : runDecoded [.addSubShift .W64 .SUBS .xzr r q .LSL 0] s =
      (s.setPState (compareFlags (s.readReg64 r) (s.readReg64 q))).advancePC := by
    change (s.setPState (AddWithCarry64 (s.readReg64 r) (~~~(s.readReg64 q <<< 0)) true).2).advancePC = _
    rw [BitVec.shiftLeft_zero]
    rfl
  rw [run_cons,cmp,branch_effect]

end Discv5.Step.ARM64
