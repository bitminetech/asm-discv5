import ImportedProofs.Secp256k1Sign.RecordPublicARM64
import Proofs.Discv5ChallengeFindARM64Control

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.IDVerify.ARM64 (address_effect run_cons move_effect)
open Discv5.Baseline (Address)
open Discv5.Model.Closer.ARM64 (compareFlags)

set_option maxRecDepth 40000
set_option maxHeartbeats 2300000

def payloadGuard := measurePayload ++ [.bCond .HI 176]
def recordGuard := measureRecord ++ [.bCond .HI 24]

theorem sub_reg (s : State) (dst rhs : BitVec 5) :
    runDecoded [.addSubShift .W64 .SUB (.gpr dst) .x0 (.gpr rhs) .LSL 0] s =
      (s.writeReg64 (.gpr dst) (s.readReg64 .x0 - s.readReg64 (.gpr rhs))).advancePC := by
  simp [runDecoded,execInstWithSvc,execAddSubShift,shiftVal,shift64,evalAddSub,State.readReg,
    State.writeReg,addWithCarry64_sub]

variable {s : State} {base : Address} {n : Nat}

theorem payload_guard (pc : s.pc = base + 0x60) (small : n ≤ 1353)
    (cursor : s.readReg64 .x0 = s.sp + BitVec.ofNat 64 n) :
    let t := runDecoded payloadGuard s
    t.pc = base + (if 233 < n then 0x120 else 0x74) ∧ t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
      t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x0 = 4 ∧ t.readReg64 .x20 = BitVec.ofNat 64 n := by
  let v := BitVec.ofNat 64 n
  let a := (s.writeReg64 .x9 (s.sp + 0)).advancePC
  let b := (a.writeReg64 .x20 v).advancePC
  let c := b
  let d := (c.writeReg64 .x0 4).advancePC
  let q := (d.setPState (compareFlags v 233)).advancePC
  have sub : a.readReg64 .x0 - a.readReg64 .x9 = v := by
    change s.readReg64 .x0 - (s.sp + 0#64) = _
    rw [cursor]
    dsimp [v]
    bv_omega
  have run : runDecoded payloadGuard s =
      if ConditionHolds .HI (compareFlags v 233) then q.setPC (q.pc + 176) else q.advancePC := by
    simp only [payloadGuard,measurePayload,List.cons_append,List.nil_append]
    rw [run_cons,address_effect,run_cons,sub_reg]
    change runDecoded _ (a.writeReg64 .x20 (a.readReg64 .x0 - a.readReg64 .x9)).advancePC = _
    rw [sub]
    rfl
  have atBranch : q.pc = base + 0x70 := by
    change s.pc + 4 + 4 + 4 + 4 = _
    simp [pc,BitVec.add_assoc]
  have value : v.toNat = n := Nat.mod_eq_of_lt (by omega)
  rw [run,Discv5.ChallengeFind.ARM64.compare_hi,value]
  rw [show (233 : Address).toNat = 233 from rfl]
  by_cases big : 233 < n
  · simp only [decide_eq_true big,if_true,if_pos big]
    refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
    change q.pc + 176 = _
    rw [atBranch,BitVec.add_assoc];rfl
  · simp only [decide_eq_false big,Bool.false_eq_true,if_false,if_neg big]
    refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
    change q.pc + 4 = _
    rw [atBranch,BitVec.add_assoc];rfl

theorem record_guard (pc : s.pc = base + 0xf4) (small : n ≤ 1353)
    (cursor : s.readReg64 .x0 = s.sp + 1808 + BitVec.ofNat 64 n) :
    let t := runDecoded recordGuard s
    t.pc = base + (if 300 < n then 0x120 else 0x10c) ∧ t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
      t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x0 = 4 ∧ t.readReg64 .x2 = BitVec.ofNat 64 n := by
  let v := BitVec.ofNat 64 n
  let a := (s.writeReg64 .x2 (s.sp + 1808)).advancePC
  let b := (a.writeReg64 .x2 v).advancePC
  let c := (b.writeReg64 .x9 (s.readReg64 .x0)).advancePC
  let d := (c.writeReg64 .x0 4).advancePC
  let q := (d.setPState (compareFlags v 300)).advancePC
  have sub : a.readReg64 .x0 - a.readReg64 .x2 = v := by
    change s.readReg64 .x0 - (s.sp + 1808#64) = _
    rw [cursor]
    dsimp [v]
    bv_omega
  have run : runDecoded recordGuard s =
      if ConditionHolds .HI (compareFlags v 300) then q.setPC (q.pc + 24) else q.advancePC := by
    simp only [recordGuard,measureRecord,List.cons_append,List.nil_append]
    rw [run_cons,address_effect,run_cons,sub_reg]
    change runDecoded _ (a.writeReg64 .x2 (a.readReg64 .x0 - a.readReg64 .x2)).advancePC = _
    rw [sub,run_cons,move_effect]
    rfl
  have atBranch : q.pc = base + 0x108 := by
    change s.pc + 4 + 4 + 4 + 4 + 4 = _
    simp [pc,BitVec.add_assoc]
  have value : v.toNat = n := Nat.mod_eq_of_lt (by omega)
  rw [run,Discv5.ChallengeFind.ARM64.compare_hi,value]
  rw [show (300 : Address).toNat = 300 from rfl]
  by_cases big : 300 < n
  · simp only [decide_eq_true big,if_true,if_pos big]
    refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
    change q.pc + 24 = _
    rw [atBranch,BitVec.add_assoc];rfl
  · simp only [decide_eq_false big,Bool.false_eq_true,if_false,if_neg big]
    refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
    change q.pc + 4 = _
    rw [atBranch,BitVec.add_assoc];rfl

end Discv5.RecordBuild.ARM64
