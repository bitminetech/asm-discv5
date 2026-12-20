import ImportedProofs.Secp256k1Sign.PathARM64

namespace Discv5.IDSign.ARM64
open Discv5.Imported.Secp256k1Sign.Supplier
set_option maxHeartbeats 2500000
set_option maxRecDepth 40000

open Arm64 Crypto.ARM64.Imported
open Discv5.IDVerify.ARM64 (statusCode)

def test (s : State) := runDecoded [compareKey,.bCond .NE 8] s

def translate (s : State) : State :=
  if s.readReg64 .x0 = 4#64 then runDecoded statusCode (test s) else test s

theorem branch (s : State) :
    test s =
    let t := s.setPState (AddWithCarry64 (s.readReg64 .x0) (~~~4#64) true).2
    if s.readReg64 .x0 = 4#64 then t.advancePC.advancePC else t.setPC (s.pc + 12) := by
  let v := s.readReg64 .x0
  let t := s.setPState (AddWithCarry64 v (~~~4#64) true).2
  have cond : ConditionHolds .NE (AddWithCarry64 v (~~~4#64) true).2 = decide (v ≠ 4#64) := by
    change (!((AddWithCarry64 v (~~~4#64) true).1 == 0#64)) = _
    have k : (AddWithCarry64 v (~~~4#64) true).1 = v - 4#64 := by
      simp [AddWithCarry64]
      bv_decide
    rw [k]
    bv_decide
  change (if ConditionHolds .NE (AddWithCarry64 v (~~~4#64) true).2 then
      t.advancePC.setPC (t.advancePC.pc + 8) else t.advancePC.advancePC) = _
  rw [cond]
  by_cases h : v = 4#64
  · rw [if_neg (by simp [h]), if_pos h]
  · rw [if_pos (decide_eq_true h), if_neg h]
    change t.setPC (s.pc + 4#64 + 8#64) = _
    rw [BitVec.add_assoc]
    rfl

theorem status_effect (s : State) :
    (translate s).readReg64 .x0 = remap (s.readReg64 .x0) ∧ (translate s).pc = s.pc + 12 ∧
    (translate s).mem = s.mem ∧ (translate s).sp = s.sp ∧ (translate s).status = s.status := by
  unfold translate
  rw [branch]
  by_cases h : s.readReg64 .x0 = 4#64
  · simp only [if_pos h,remap,IDVerify.ARM64.status_effect]
    refine ⟨rfl,?_,rfl,rfl,rfl⟩
    change s.pc + 4#64 + 4#64 + 4#64 = _
    simp [BitVec.add_assoc]
  · simp only [if_neg h,remap]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩

open Crypto.Secp256k1.Sign.ARM64
open Discv5.Imported.Secp256k1Sign.Supplier.ARM64 (Ready answer)

theorem translated_answer {fast os base} {c : Call fast os base} {x : Input}
    {env events out} (input : Ready c x) (run : c.Execution env events out) :
    (translate out.cpu).readReg64 .x0 = BitVec.ofNat 64 (status (reference x)) ∧
    Writes c.cpu.mem (translate out.cpu).mem
      (c.cpu.readReg64 .x2) (out.cpu.readReg64 .x0) (reference x) := by
  have h := answer (c := c) (x := x) (AtSigner.bound input) run
  have e := status_effect out.cpu
  rw [e.2.2.1]
  exact ⟨e.1.trans h.code,h⟩

end Discv5.IDSign.ARM64
