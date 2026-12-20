import ImportedProofs.Secp256k1Sign.RecordChangeOpenARM64

namespace Discv5.RecordChange.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.ARM64 (read_word)
open Discv5.IDVerify.ARM64 (run_cons move_effect address_effect)

set_option maxHeartbeats 3300000
set_option maxRecDepth 36000

def kind (s : State) := s.mem.read64 (s.readReg64 .x19 + 8)
def dispatch (s : State) := runDecoded (selectEvent ++ [.bCond .NE 20]) s

private theorem compare_event (s : State) :
    runDecoded [.addSubImm .W64 .SUBS .xzr .x9 4 false, .bCond .NE 20] s =
      let v := s.readReg64 .x9
      let t := s.setPState (AddWithCarry64 v (~~~4#64) true).2
      if v = 4#64 then t.advancePC.advancePC else t.setPC (s.pc + 24) := by
  let v := s.readReg64 .x9
  let t := s.setPState (AddWithCarry64 v (~~~4#64) true).2
  have cond : ConditionHolds .NE (AddWithCarry64 v (~~~4#64) true).2 = decide (v ≠ 4#64) := by
    change (!((AddWithCarry64 v (~~~4#64) true).1 == 0#64)) = _
    have k : (AddWithCarry64 v (~~~4#64) true).1 = v - 4#64 := by
      simp [AddWithCarry64]
      bv_decide
    rw [k]
    bv_decide
  change (if ConditionHolds .NE (AddWithCarry64 v (~~~4#64) true).2 then
    t.advancePC.setPC (t.advancePC.pc + 20) else t.advancePC.advancePC) = _
  rw [cond]
  by_cases h : v = 4#64
  · rw [if_neg (by simp [h]),if_pos h]
  · rw [if_pos (decide_eq_true h),if_neg h]
    change t.setPC (s.pc + 4#64 + 20#64) = _
    rw [BitVec.add_assoc]; rfl

theorem dispatch_effect (s : State) (base : Address) (pc : s.pc = base + 64)
    (read : s.mem.canRead (s.readReg64 .x19 + 8) 8 = true) :
    let t := dispatch s
    t.pc = base + (if kind s = 4#64 then 76 else 92) ∧
    t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
    ∀ r : BitVec 5, 19 ≤ r.toNat → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have load : runDecoded [.ldr .W64 .X64 false .x9 (.Offset .x19 8)] s =
      (s.writeReg64 .x9 (kind s)).advancePC := read_word s 9 19 8 (by decide) read
  dsimp only [dispatch,selectEvent,List.cons_append,List.nil_append]
  rw [run_cons,load,compare_event]
  have v : (s.writeReg64 .x9 (kind s)).advancePC.readReg64 .x9 = kind s := by
    simp [State.advancePC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write]
  dsimp only
  rw [v]
  split <;> refine ⟨?_,rfl,rfl,rfl,fun r hr => ?_⟩
  all_goals first
    | solve | simp [State.advancePC,State.setPState,State.setPC,State.writeReg64,pc,BitVec.add_assoc]
    | have ne : r ≠ 9#5 := by rintro rfl; exact (by decide : ¬ 19 ≤ (9#5).toNat) hr
      simp [State.advancePC,State.setPState,State.setPC,State.readReg64,State.writeReg64,
        RegFile.read,RegFile.write,ne]

theorem endpoint_args (s : State) :
    let t := runDecoded endpointArgs s
    t.pc = s.pc + 8 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧
    t.readReg64 .x0 = s.readReg64 .x20 ∧ t.readReg64 .x1 = s.readReg64 .x19 + 16 := by
  dsimp only [endpointArgs]
  rw [run_cons,move_effect,address_effect]
  simp [State.advancePC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write,BitVec.add_assoc]

theorem entry_args (s : State)
    (key : s.mem.canRead (s.readReg64 .x19 + 16) 8 = true)
    (value : s.mem.canRead (s.readReg64 .x19 + 40) 8 = true) :
    let t := runDecoded entryArgs s
    t.pc = s.pc + 20 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧
    t.readReg64 .x0 = s.readReg64 .x20 ∧ t.readReg64 .x1 = s.readReg64 .x19 + 24 ∧
    t.readReg64 .x2 = s.mem.read64 (s.readReg64 .x19 + 16) ∧
    t.readReg64 .x3 = s.readReg64 .x19 + 48 ∧
    t.readReg64 .x4 = s.mem.read64 (s.readReg64 .x19 + 40) := by
  dsimp only [entryArgs]
  rw [run_cons,move_effect,run_cons,address_effect,run_cons]
  unfold Reg.x2 Reg.x4 Reg.x19
  rw [read_word _ 2#5 19#5 16 (by decide),run_cons,address_effect,read_word _ 4#5 19#5 40 (by decide)]
  all_goals simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,BitVec.add_assoc] <;> first | exact key | exact value

end Discv5.RecordChange.ARM64
