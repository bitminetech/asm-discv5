import ImportedProofs.Secp256k1Sign.WhoPendingARM64
import Proofs.Discv5ChallengeFindARM64Control

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.Model.Closer.ARM64 (compare_carry)

set_option maxRecDepth 36000

def sequenceTest : List Instr :=
  [.addSubShift .W64 .SUBS .xzr .x9 .x10 .LSL 0,.bCond .CS 24]

theorem sequence_decoded (l : LinkLayout) :
    (block l (.test .attach)).drop 8 = sequenceTest := rfl

theorem sequence_check (s : State) (base : Address) (pc : s.pc = base + 392) :
    let t := runDecoded sequenceTest s
    t.pc = base + (if (s.readReg64 .x9).toNat < (s.readReg64 .x10).toNat then 400 else 420) ∧
    t.regs = s.regs ∧ t.sp = s.sp ∧ t.mem = s.mem ∧ t.status = s.status := by
  let a := s.readReg64 .x9
  let b := s.readReg64 .x10
  let f := (AddWithCarry64 a (~~~b) true).2
  let u := (s.setPState f).advancePC
  have result : runDecoded sequenceTest s =
      if ConditionHolds .CS f then u.setPC (u.pc + 24) else u.advancePC := by
    have cmp : runDecoded [.addSubShift .W64 .SUBS .xzr .x9 .x10 .LSL 0] s = u := by
      simp [runDecoded,execInstWithSvc,execAddSubShift,shiftVal,shift64,evalAddSub,State.readReg,
        State.writeReg,State.writeReg64,u,f,a,b]
    rw [sequenceTest,Discv5.IDVerify.ARM64.run_cons,cmp]
    rfl
  rw [result,show ConditionHolds .CS f = decide (b.toNat ≤ a.toNat) from compare_carry a b]
  by_cases lt : a.toNat < b.toNat
  · rw [if_neg (by simp [Nat.not_le.mpr lt]),if_pos lt]
    exact ⟨by change s.pc + 4 + 4 = _;rw [pc];bv_omega,rfl,rfl,rfl,rfl⟩
  · rw [if_pos (decide_eq_true (Nat.le_of_not_lt lt)),if_neg lt]
    exact ⟨by change s.pc + 4 + 24 = _;rw [pc];bv_omega,rfl,rfl,rfl,rfl⟩

end Discv5.OnWhoareyou.ARM64
