import ImportedProofs.Discv5PacketDecode.RISCV64.LocalState

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def lowerSite : Site := sites0[19]'(by decide)
def limitSite : Site := sites1[0]'(by decide)
def upperSite : Site := sites1[1]'(by decide)

def lowerCheck (s : CPU) : CPU := (⟨.branch .ltu 21 17 496, 4⟩ : Instruction).step s
def writeLimit (s : CPU) : CPU := (⟨.addi 17 0 1280, 4⟩ : Instruction).step s
def upperCheck (s : CPU) : CPU := (⟨.branch .ltu 17 21 488, 4⟩ : Instruction).step s

theorem check_lower (linked : LinkedImage) (s : CPU) (count : Nat)
    (pc : s.pc = linkedAddress linked + 44#64) (limit : s.reg 17 = 63#64)
    (size : (s.reg 21).toNat = count) :
    (lowerCheck s).pc = (if count < 63 then linkedAddress linked + 540#64
      else linkedAddress linked + 48#64) ∧
    (lowerCheck s).regs = s.regs ∧ (lowerCheck s).mem = s.mem := by
  unfold lowerCheck
  simp only [Instruction.step, Branch.taken, BitVec.ult_eq_decide, limit, size]
  by_cases small : count < 63 <;> simp [small, pc, CPU.advance, BitVec.add_assoc]

theorem check_upper (linked : LinkedImage) (s : CPU) (count : Nat)
    (pc : s.pc = linkedAddress linked + 48#64) (size : (s.reg 21).toNat = count) :
    (upperCheck (writeLimit s)).pc = (if 1280 < count then linkedAddress linked + 540#64
      else linkedAddress linked + 56#64) ∧
    (upperCheck (writeLimit s)).regs = (writeLimit s).regs ∧
    (upperCheck (writeLimit s)).mem = s.mem := by
  have limit : (writeLimit s).reg 17 = 1280#64 := by
    change ((s.advance 4).put 17 (s.reg 0 + 1280)).reg 17 = _
    simp (config := {decide := true}) [reg_put]
    rfl
  have size' : ((writeLimit s).reg 21).toNat = count := by
    simpa (config := {decide := true}) [writeLimit, Instruction.step, reg_put, reg_advance] using size
  unfold upperCheck
  simp only [Instruction.step, Branch.taken, BitVec.ult_eq_decide, limit, size']
  by_cases big : 1280 < count <;>
    simp [big, pc, CPU.advance, BitVec.add_assoc, writeLimit, Instruction.step]

theorem with_lower {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 44#64)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (executable : s.mem.canExec (linkedAddress linked) fetchExtent = true) :
    LogicalLocalPath linked (linkedAddress linked) s [lowerSite] (lowerCheck s) := by
  have present : siteAt linked 44 = some lowerSite := by cases linked <;> rfl
  exact local_step (op := .branch .ltu 21 17 496) present rfl (by decide +kernel) pc loaded executable
    (fun _ h => False.elim (List.not_mem_nil h))

theorem with_upper {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 48#64)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (executable : s.mem.canExec (linkedAddress linked) fetchExtent = true) :
    LogicalLocalPath linked (linkedAddress linked) s [limitSite, upperSite] (upperCheck (writeLimit s)) := by
  have set : siteAt linked 48 = some limitSite := by cases linked <;> rfl
  have test : siteAt linked 52 = some upperSite := by cases linked <;> rfl
  have atTest : (writeLimit s).pc = linkedAddress linked + 52#64 := by
    simp [writeLimit, Instruction.step, pc, BitVec.add_assoc]
  have m : (writeLimit s).mem = s.mem := rfl
  have a : LogicalLocalPath linked (linkedAddress linked) s [limitSite] (writeLimit s) :=
    local_step (op := .addi 17 0 1280) set rfl (by decide +kernel) pc loaded executable
      (fun _ h => False.elim (List.not_mem_nil h))
  have b : LogicalLocalPath linked (linkedAddress linked) (writeLimit s) [upperSite]
      (upperCheck (writeLimit s)) :=
    local_step (op := .branch .ltu 17 21 488) test rfl (by decide +kernel) atTest
      (m.symm ▸ loaded) (m.symm ▸ executable) (fun _ h => False.elim (List.not_mem_nil h))
  exact a.append b

def guardSites (count : Nat) : List Site :=
  [lowerSite] ++ if count < 63 then [] else [limitSite, upperSite]

def guarded (s : CPU) (count : Nat) : CPU :=
  if count < 63 then lowerCheck s else upperCheck (writeLimit (lowerCheck s))

theorem guard_bounds {linked : LinkedImage} {before : CPU} {count : Nat}
    (pc : before.pc = linkedAddress linked + 44#64)
    (lim : before.reg 17 = 63#64) (size : (before.reg 21).toNat = count)
    (loaded : WrapperLoaded linked (linkedAddress linked) before.mem)
    (x : before.mem.canExec (linkedAddress linked) fetchExtent = true) :
    let after := guarded before count
    LogicalLocalPath linked (linkedAddress linked) before (guardSites count) after ∧
    after.pc = (if 63 ≤ count ∧ count ≤ 1280 then linkedAddress linked + 56#64
      else linkedAddress linked + 540#64) ∧
    after.mem = before.mem ∧
    (∀ r, r ≠ 17 → after.reg r = before.reg r) := by
  dsimp only
  have shape := check_lower linked before count pc lim size
  have lo := with_lower pc loaded x
  by_cases small : count < 63
  · have rejected : ¬ (63 ≤ count ∧ count ≤ 1280) := by omega
    simp only [guarded, guardSites, if_pos small, List.append_nil, if_neg rejected]
    exact ⟨lo, shape.1.trans (if_pos small), shape.2.2,
      fun r _ => congrArg (fun regs => ({before with regs := regs} : CPU).reg r) shape.2.1⟩
  · simp only [guarded, guardSites, if_neg small]
    have loPc := shape.1.trans (if_neg small)
    have loSize : ((lowerCheck before).reg 21).toNat = count :=
      (congrArg (fun regs => (({before with regs := regs} : CPU).reg 21).toNat) shape.2.1).trans size
    have hi := with_upper loPc (shape.2.2.symm ▸ loaded) (shape.2.2.symm ▸ x)
    have hiShape := check_upper linked (lowerCheck before) count loPc loSize
    refine ⟨lo.append hi, hiShape.1.trans ?_, hiShape.2.2.trans shape.2.2, ?_⟩
    · by_cases huge : 1280 < count
      · simp [huge, show ¬(63 ≤ count ∧ count ≤ 1280) by omega]
      · simp [huge, show 63 ≤ count ∧ count ≤ 1280 by omega]
    · intro r same
      rw [show (upperCheck (writeLimit (lowerCheck before))).reg r = (writeLimit (lowerCheck before)).reg r
        from congrArg (fun regs => ({before with regs := regs} : CPU).reg r) hiShape.2.1]
      change (((lowerCheck before).advance 4).put 17 ((lowerCheck before).reg 0 + 1280)).reg r = _
      by_cases zero : r = 0
      · subst r; rfl
      rw [reg_put, if_neg zero, if_neg same, reg_advance]
      exact congrArg (fun regs => ({before with regs := regs} : CPU).reg r) shape.2.1

end Discv5.PacketDecode.RISCV64
