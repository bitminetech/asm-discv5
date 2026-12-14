import ImportedProofs.Discv5PacketDecode.RISCV64.ProtocolByte

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def protocolCompareSite : Site := sites3[1]'(by decide)
def protocolIncrementSite : Site := sites3[2]'(by decide)
def protocolLimitSite : Site := sites3[3]'(by decide)
def protocolLoopSite : Site := sites3[4]'(by decide)

def protocolCompare (s : CPU) : CPU := (⟨.branch .ne 28 29 356, 4⟩ : Instruction).step s
def protocolIncrement (s : CPU) : CPU := (⟨.addi 5 5 1, 2⟩ : Instruction).step s
def protocolLimit (s : CPU) : CPU := (⟨.addi 17 0 6, 2⟩ : Instruction).step s
def protocolLoop (s : CPU) : CPU := (⟨.branch .ltu 5 17 (-24), 4⟩ : Instruction).step s

theorem protocol_compare_shape {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 184#64) :
    (protocolCompare s).pc = (if s.reg 28 = s.reg 29
      then linkedAddress linked + 188#64 else linkedAddress linked + 540#64) ∧
    (protocolCompare s).regs = s.regs ∧ (protocolCompare s).mem = s.mem := by
  unfold protocolCompare
  simp only [Instruction.step, Branch.taken]
  by_cases matchByte : s.reg 28#5 = s.reg 29#5 <;>
    simp [matchByte, pc, CPU.advance, BitVec.add_assoc]

theorem protocol_compare_executed {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 184#64)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (executable : s.mem.canExec (linkedAddress linked) fetchExtent = true) :
    LogicalLocalPath linked (linkedAddress linked) s [protocolCompareSite] (protocolCompare s) := by
  have site : siteAt linked 184 = some protocolCompareSite := by cases linked <;> rfl
  exact local_step (op := .branch .ne 28 29 356) site rfl (by decide +kernel) pc loaded executable
    (fun _ h => False.elim (List.not_mem_nil h))

def protocolContinue (s : CPU) : CPU := protocolLoop (protocolLimit (protocolIncrement s))
def protocolContinueSites : List Site := [protocolIncrementSite, protocolLimitSite, protocolLoopSite]

theorem protocol_continue_shape {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 188#64) :
    (protocolContinue s).pc = (if (s.reg 5 + 1#64).toNat < 6
      then linkedAddress linked + 168#64 else linkedAddress linked + 196#64) ∧
    (protocolContinue s).mem = s.mem ∧
    (protocolContinue s).reg 5 = s.reg 5 + 1#64 ∧
    ∀ r, r ≠ 5#5 → r ≠ 17#5 → (protocolContinue s).reg r = s.reg r := by
  have nextCount : (protocolLimit (protocolIncrement s)).reg 5 = s.reg 5 + 1#64 := by
    simp (config := {decide := true}) [protocolLimit, protocolIncrement, Instruction.step, reg_put,
      reg_advance]
  have limit : (protocolLimit (protocolIncrement s)).reg 17 = 6#64 := by
    have z : (protocolIncrement s).reg 0#5 = 0#64 := rfl
    simp (config := {decide := true}) [protocolLimit, Instruction.step, reg_put, z]
  have here : (protocolLimit (protocolIncrement s)).pc = linkedAddress linked + 192#64 := by
    simp [protocolLimit, protocolIncrement, Instruction.step, pc, BitVec.add_assoc]
  unfold protocolContinue protocolLoop
  simp only [Instruction.step, Branch.taken, BitVec.ult_eq_decide, nextCount, limit]
  have six : (6#64).toNat = 6 := rfl
  rw [six]
  have preserved : ∀ r, r ≠ 5#5 → r ≠ 17#5 →
      (protocolLimit (protocolIncrement s)).reg r = s.reg r := by
    intro r a b
    by_cases z : r = 0#5
    · subst r; rfl
    · simp only [protocolLimit, protocolIncrement, Instruction.step]
      simp only [reg_put, reg_advance]
      change (if r = 0#5 then 0#64 else if r = 17#5 then _ else
        if r = 0#5 then 0#64 else if r = 5#5 then _ else s.reg r) = s.reg r
      simp [z, a, b]
  split
  · rename_i take
    have remains : (s.reg 5 + 1#64).toNat < 6 := of_decide_eq_true take
    rw [if_pos remains]
    constructor
    · change (protocolLimit (protocolIncrement s)).pc + (-24 : BitVec 64) = _
      rw [here, BitVec.add_assoc]
      rfl
    · simp only [CPU.reg] at nextCount preserved ⊢
      exact ⟨rfl, nextCount, preserved⟩
  · rename_i take
    have remains : ¬ (s.reg 5 + 1#64).toNat < 6 := fun h => take (decide_eq_true h)
    rw [if_neg remains, pc_advance, here, BitVec.add_assoc]
    exact ⟨rfl, rfl, nextCount, preserved⟩

theorem protocol_continue_executed {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 188#64)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (executable : s.mem.canExec (linkedAddress linked) fetchExtent = true) :
    LogicalLocalPath linked (linkedAddress linked) s protocolContinueSites (protocolContinue s) := by
  have inc : siteAt linked 188 = some protocolIncrementSite := by cases linked <;> rfl
  have lim : siteAt linked 190 = some protocolLimitSite := by cases linked <;> rfl
  have loop : siteAt linked 192 = some protocolLoopSite := by cases linked <;> rfl
  have atLimit : (protocolIncrement s).pc = linkedAddress linked + 190#64 := by
    simp [protocolIncrement, Instruction.step, pc, BitVec.add_assoc]
  have atLoop : (protocolLimit (protocolIncrement s)).pc = linkedAddress linked + 192#64 := by
    simp [protocolLimit, Instruction.step, atLimit, BitVec.add_assoc]
  have a : LogicalLocalPath linked (linkedAddress linked) s [protocolIncrementSite] (protocolIncrement s) :=
    local_step (op := .addi 5 5 1) inc rfl (by decide +kernel) pc loaded executable
      (fun _ h => False.elim (List.not_mem_nil h))
  have b : LogicalLocalPath linked (linkedAddress linked) (protocolIncrement s) [protocolLimitSite]
      (protocolLimit (protocolIncrement s)) :=
    local_step (op := .addi 17 0 6) lim rfl (by decide +kernel) atLimit loaded executable
      (fun _ h => False.elim (List.not_mem_nil h))
  have c : LogicalLocalPath linked (linkedAddress linked) (protocolLimit (protocolIncrement s))
      [protocolLoopSite] (protocolContinue s) :=
    local_step (op := .branch .ltu 5 17 (-24)) loop rfl (by decide +kernel) atLoop loaded executable
      (fun _ h => False.elim (List.not_mem_nil h))
  exact a.append (b.append c)

end Discv5.PacketDecode.RISCV64
