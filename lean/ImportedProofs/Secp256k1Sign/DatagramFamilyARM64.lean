import ImportedProofs.Secp256k1Sign.DatagramOpenARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.RecordBuild.ARM64 (read_word)
open Discv5.IDVerify.ARM64 (run_cons move_effect address_effect)

set_option maxHeartbeats 3300000
set_option maxRecDepth 36000

def familyWord (s : State) := s.mem.read64 (s.readReg64 (.gpr 28) + 40)
def familyTest : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset (.gpr 28) 40),.addSubImm .W64 .SUBS .xzr .x9 4 false]

theorem family_decoded (l : LinkLayout) :
    block l .family = familyTest ++ [.bCond .NE 12] := rfl

def dispatch (s : State) := runDecoded (familyTest ++ [.bCond .NE 12]) s

private theorem compare_event (s : State) :
    runDecoded [.addSubImm .W64 .SUBS .xzr .x9 4 false, .bCond .NE 12] s =
      let v := s.readReg64 .x9
      let t := s.setPState (AddWithCarry64 v (~~~4#64) true).2
      if v = 4#64 then t.advancePC.advancePC else t.setPC (s.pc + 16) := by
  let v := s.readReg64 .x9
  let t := s.setPState (AddWithCarry64 v (~~~4#64) true).2
  have cond : ConditionHolds .NE (AddWithCarry64 v (~~~4#64) true).2 = decide (v ≠ 4#64) := by
    change (!((AddWithCarry64 v (~~~4#64) true).1 == 0#64)) = _
    rw [addWithCarry64_sub]
    have eq : v - 4#64 = 0#64 ↔ v = 4#64 := by
      constructor
      · intro h
        simpa [h] using (BitVec.sub_add_cancel v 4#64).symm
      · intro h
        simp [h]
    apply Bool.eq_iff_iff.mpr
    simp [eq]
  change (if ConditionHolds .NE (AddWithCarry64 v (~~~4#64) true).2 then
    t.advancePC.setPC (t.advancePC.pc + 12) else t.advancePC.advancePC) = _
  rw [cond]
  by_cases h : v = 4#64
  · rw [if_neg (by simp [h]),if_pos h]
  · rw [if_pos (decide_eq_true h),if_neg h]
    change t.setPC (s.pc + 4#64 + 12#64) = _
    rw [BitVec.add_assoc]; rfl

theorem family_effect (s : State) (base : Address) (pc : s.pc = base + 52)
    (read : s.mem.canRead (s.readReg64 (.gpr 28) + 40) 8 = true) :
    let t := dispatch s
    t.pc = base + (if familyWord s = 4#64 then 64 else 72) ∧
    t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
    ∀ r : BitVec 5, 19 ≤ r.toNat → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have load : runDecoded [.ldr .W64 .X64 false .x9 (.Offset (.gpr 28) 40)] s =
      (s.writeReg64 .x9 (familyWord s)).advancePC := read_word s 9 28 40 (by decide) read
  dsimp only [dispatch,familyTest,List.cons_append,List.nil_append]
  rw [run_cons,load,compare_event]
  have v : (s.writeReg64 .x9 (familyWord s)).advancePC.readReg64 .x9 = familyWord s := by
    simp [State.advancePC,State.readReg64,State.writeReg64,RegFile.read,RegFile.write]
  dsimp only
  rw [v]
  split <;> refine ⟨?_,rfl,rfl,rfl,fun r hr => ?_⟩
  all_goals first
    | solve | simp [State.advancePC,State.setPState,State.setPC,State.writeReg64,pc,BitVec.add_assoc]
    | have ne : r ≠ 9#5 := by rintro rfl; exact (by decide : ¬ 19 ≤ (9#5).toNat) hr
      simp [State.advancePC,State.setPState,State.setPC,State.readReg64,State.writeReg64,
        RegFile.read,RegFile.write,ne]

end Discv5.OnDatagram.ARM64
