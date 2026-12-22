import ImportedProofs.Secp256k1Sign.StepRangeARM64
import Proofs.Discv5StepCapacity

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

open Discv5.Model.Closer.ARM64 (compareFlags compare_carry)

def headerCode : List Instr :=
  [.moveWide .W64 .MOVZ .x0 1 0,.ldr .W64 .X64 false .x9 (.Offset (.gpr 23) 0),
   .addSubImm .W64 .SUBS .x9 .x9 24 false,.bCond .CC 208]

def fixedCode : List Instr :=
  [.addSubImm .W64 .SUBS .x9 .x9 8 true,.bCond .CC 200]

def slotsCode : List Instr :=
  [.bitfield .W64 .UBFM .x10 .x9 14 63,
   .addSubShift .W64 .SUBS .xzr .x10 (.gpr 26) .LSL 0,.bCond .CC 188]

theorem budget_decoded (l : LinkLayout) :
    ((instructions l).drop 115).take 9 = headerCode ++ fixedCode ++ slotsCode := rfl

theorem slots_shift (s : State) :
    runDecoded [.bitfield .W64 .UBFM .x10 .x9 14 63] s =
      (s.writeReg64 .x10 (s.readReg64 .x9 >>> 14)).advancePC := by
  simp (config := {decide := true}) [runDecoded,execInstWithSvc,execBitfield,evalBitfield,State.readReg,State.writeReg]

def debit (s : State) (n jump : Word) :=
  tested (s.writeReg64 .x9 (s.readReg64 .x9 - n)) .below (s.readReg64 .x9) n jump

theorem debit_effect (s : State) (n : BitVec 12) (shift : Bool) (jump : Word) :
    let amount := if shift then n.zeroExtend 64 <<< 12 else n.zeroExtend 64
    runDecoded [.addSubImm .W64 .SUBS .x9 .x9 n shift,.bCond .CC jump] s =
      debit s amount jump := by
  dsimp only [debit]
  rw [run_cons, ← branch_effect]
  have sub : ∀ a : Word, (AddWithCarry64 (s.readReg64 .x9) (~~~a) true).1 = s.readReg64 .x9 - a :=
    fun _ => addWithCarry64_sub _ _
  cases shift <;>
    simp only [Bool.false_eq_true, if_false, if_true,runDecoded,execInstWithSvc,execAddSubImm,
      evalAddSub,State.readReg,State.writeReg,sub] <;> rfl

def actionSize (s : State) := s.mem.read64 (s.readReg64 (.gpr 23))
def eventCount (s : State) := s.readReg64 (.gpr 26)

theorem Kept.trans {s t u : State} (st : Kept s t) (tu : Kept t u) : Kept s u :=
  ⟨tu.live.trans st.live,tu.stack.trans st.stack,tu.memory.trans st.memory,
    fun r hr => (tu.args r hr).trans (st.args r hr),tu.status.trans st.status⟩

theorem header_effect (s : State) (base : Word) (pc : s.pc = base + 460)
    (read : s.mem.canRead (s.readReg64 (.gpr 23)) 8 = true) :
    let t := runDecoded headerCode s
    t.pc = base + (if actionSize s < 24 then 680 else 476) ∧
    t.readReg64 .x9 = actionSize s - 24 ∧ Kept (s.writeReg64 .x0 1) t := by
  have load (u : State) (h : u.mem.canRead (u.readReg64 (.gpr 23)) 8 = true) :
      runDecoded [.ldr .W64 .X64 false .x9 (.Offset (.gpr 23) 0)] u =
        (u.writeReg64 .x9 (actionSize u)).advancePC := by
    simpa [actionSize,Reg.x9] using read_word u 9 23 0 (by decide) (by simpa using h)
  unfold headerCode
  rw [run_cons,move_imm,run_cons,load _ (by exact read),debit_effect]
  dsimp only
  refine ⟨?_,?_,rfl,rfl,rfl,fun r hr => ?_,rfl⟩
  · simp (config := {decide := true}) [tested,Test.taken,State.setPC,State.advancePC,actionSize,
      State.writeReg64,State.readReg64,RegFile.write,RegFile.read,pc,BitVec.add_assoc,debit,BitVec.lt_def]
    split <;> rfl
  · rfl
  · have h9 : r ≠ 9#5 := by bv_omega
    simp [debit,tested,State.setPState,State.setPC,State.advancePC,State.writeReg64,State.readReg64,
      RegFile.write,RegFile.read,h9]

theorem fixed_effect (s : State) (base : Word) (pc : s.pc = base + 476) :
    let t := runDecoded fixedCode s
    t.pc = base + (if s.readReg64 .x9 < 32768 then 680 else 484) ∧
    t.readReg64 .x9 = s.readReg64 .x9 - 32768 ∧ Kept s t := by
  unfold fixedCode
  rw [debit_effect]
  dsimp only
  refine ⟨?_,rfl,rfl,rfl,rfl,fun r hr => ?_,rfl⟩
  · simp (config := {decide := true}) [tested,Test.taken,State.setPC,State.writeReg64,
      pc,BitVec.add_assoc,debit,BitVec.lt_def]
    split <;> rfl
  · have h9 : r ≠ 9#5 := by bv_omega
    simp [debit,tested,State.setPState,State.setPC,State.writeReg64,State.readReg64,
      RegFile.write,RegFile.read,h9]

theorem slots_effect (s : State) (base : Word) (pc : s.pc = base + 484) :
    let t := runDecoded slotsCode s
    t.pc = base + (if s.readReg64 .x9 >>> 14 < eventCount s then 680 else 496) ∧ Kept s t := by
  unfold slotsCode
  rw [run_cons,slots_shift,show runDecoded
    [.addSubShift .W64 .SUBS .xzr .x10 (.gpr 26) .LSL 0,.bCond .CC 188] _ = _
    from test_reg _ .below .x10 (.gpr 26) 188]
  dsimp only
  refine ⟨?_,rfl,rfl,rfl,fun r hr => ?_,rfl⟩
  · simp (config := {decide := true}) [tested,Test.taken,State.setPC,State.advancePC,eventCount,
      State.writeReg64,State.readReg64,RegFile.write,RegFile.read,pc,BitVec.add_assoc,BitVec.lt_def]
    split <;> rfl
  · have h10 : r ≠ 10#5 := by bv_omega
    simp [tested,State.setPState,State.setPC,State.advancePC,State.writeReg64,State.readReg64,
      RegFile.write,RegFile.read,h10]

end Discv5.Step.ARM64
