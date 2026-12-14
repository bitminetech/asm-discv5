import ImportedProofs.Discv5PacketDecode.RISCV64.Copy

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

def beforeClamp : List Site := (sites1.drop 8).take 2
def clampTest : Site := sites1[10]'(by decide)
def clampMove : Site := sites1[11]'(by decide)

def clampArgs (s : CPU) : CPU := run
  [⟨.addi 5 21 (-16#64), 4⟩, ⟨.addi 6 0 496, 4⟩] s

def clampBranch (s : CPU) : CPU := (⟨.branch .geu 6 5 6, 4⟩ : Instruction).step s
def clampTake (s : CPU) : CPU := (⟨.add 5 0 6, 2⟩ : Instruction).step s

def clamped (s : CPU) (n : Nat) : CPU :=
  if n - 16 ≤ 496 then clampBranch (clampArgs s) else clampTake (clampBranch (clampArgs s))

def clampSites (n : Nat) : List Site :=
  beforeClamp ++ [clampTest] ++ if n - 16 ≤ 496 then [] else [clampMove]

theorem clamp_args_shape (s : CPU) :
    (clampArgs s).reg 5 = s.reg 21 + (-16#64) ∧ (clampArgs s).reg 6 = 496#64 ∧
    (clampArgs s).mem = s.mem ∧ (clampArgs s).pc = s.pc + 8#64 := by
  simp only [clampArgs, run, List.foldl_cons, List.foldl_nil, Instruction.step, reg_put, reg_advance,
    memory_put, memory_advance, pc_put, pc_advance, BitVec.add_assoc]
  simp (config := {decide := true})

theorem clamp_branch_shape (s : CPU) (count : Nat)
    (size : (s.reg 5).toNat = count)
    (threshold : s.reg 6 = 496#64) :
    (clampBranch s).pc = s.pc + (if count ≤ 496 then 6#64 else 4#64) ∧
    (clampBranch s).regs = s.regs ∧ (clampBranch s).mem = s.mem := by
  unfold clampBranch
  simp only [Instruction.step, Branch.taken, BitVec.ult_eq_decide, threshold, size]
  by_cases fit : count ≤ 496
  · have denied : ¬ 496 < count := by omega
    simp [fit, denied]
  · have exceeded : 496 < count := by omega
    simp [fit, exceeded, CPU.advance]

theorem clamp_after {linked : LinkedImage} {s : CPU} {n : Nat}
    (pc : s.pc = linkedAddress linked + 72#64) (rawSize : (s.reg 21).toNat = n)
    (large : 16 ≤ n)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (x : s.mem.canExec (linkedAddress linked) fetchExtent = true) :
    LogicalLocalPath linked (linkedAddress linked) s (clampSites n) (clamped s n) ∧
    (clamped s n).pc = linkedAddress linked + 86#64 ∧
    ((clamped s n).reg 5).toNat = min (n - 16) 496 ∧ (clamped s n).mem = s.mem := by
  have ordered : linearSpans 72 beforeClamp 80 := by decide +kernel
  have code : beforeClamp.filterMap projectedInstruction =
      [⟨.addi 5 21 (-16#64), 4⟩, ⟨.addi 6 0 496, 4⟩] := by decide +kernel
  have block : ∀ site ∈ beforeClamp, site ∈ sites linked := by
    intro site member
    have present : site ∈ sites1 := List.mem_of_mem_drop (List.mem_of_mem_take member)
    unfold sites
    simp only [List.mem_append]
    tauto
  have allowed : ∀ a ∈ Discv5.Reseed.RISCV64.dataTrace
      (beforeClamp.filterMap projectedInstruction) s, a.permitted s.mem = true := by
    rw [code]
    exact fun _ h => False.elim (List.not_mem_nil h)
  obtain ⟨initialPath, pos⟩ := (LinearMemory.of_trace ordered loaded x allowed).replay ordered block
    (image_fits linked) (image_aligned linked) pc
  rw [code] at initialPath pos
  have known : LogicalLocalPath linked (linkedAddress linked) s beforeClamp (clampArgs s) := initialPath
  have argPC : (clampArgs s).pc = linkedAddress linked + 80#64 := pos
  obtain ⟨lengthBV, limit, mem, _⟩ := clamp_args_shape s
  have length : ((clampArgs s).reg 5).toNat = n - 16 := by
    have fits : (16#64).toNat ≤ (s.reg 21).toNat := by rw [rawSize]; exact large
    rw [lengthBV, ← BitVec.sub_eq_add_neg, BitVec.toNat_sub_of_le fits, rawSize]
    rfl
  have edge : siteAt linked 80 = some clampTest := by cases linked <;> rfl
  have branch : LogicalLocalPath linked (linkedAddress linked) (clampArgs s) [clampTest]
      (clampBranch (clampArgs s)) :=
    local_step (op := .branch .geu 6 5 6) edge rfl (by decide +kernel) argPC (mem.symm ▸ loaded)
      (mem.symm ▸ x) (fun _ h => False.elim (List.not_mem_nil h))
  obtain ⟨branchPC, branchRegs, branchMem⟩ := clamp_branch_shape (clampArgs s) (n - 16) length limit
  by_cases fit : n - 16 ≤ 496
  · simp only [clamped, clampSites, if_pos fit, List.append_nil, Nat.min_eq_left fit]
    refine ⟨known.append branch, ?_, ?_, branchMem.trans mem⟩
    · rw [branchPC, if_pos fit, argPC, BitVec.add_assoc]
      rfl
    · exact (congrArg (fun regs => (({s with regs := regs} : CPU).reg 5).toNat) branchRegs).trans length
  · have branchPos : (clampBranch (clampArgs s)).pc = linkedAddress linked + 84#64 := by
      rw [branchPC, if_neg fit, argPC, BitVec.add_assoc]
      rfl
    have branchMemory := branchMem.trans mem
    have move : siteAt linked 84 = some clampMove := by cases linked <;> rfl
    have moved : LogicalLocalPath linked (linkedAddress linked) (clampBranch (clampArgs s))
        [clampMove] (clampTake (clampBranch (clampArgs s))) :=
      local_step (op := .add 5 0 6) move rfl (by decide +kernel) branchPos
        (branchMemory.symm ▸ loaded) (branchMemory.symm ▸ x) (fun _ h => False.elim (List.not_mem_nil h))
    have limitReg : (clampBranch (clampArgs s)).reg 6 = 496#64 :=
      (congrArg (fun regs => ({s with regs := regs} : CPU).reg 6) branchRegs).trans limit
    simp only [clamped, clampSites, if_neg fit, Nat.min_eq_right (by omega : 496 ≤ n - 16)]
    refine ⟨(known.append branch).append moved, ?_, ?_, branchMemory⟩
    · simp [clampTake, Instruction.step, branchPos, BitVec.add_assoc]
    · change ((((clampBranch (clampArgs s)).advance 2).put 5
        ((clampBranch (clampArgs s)).reg 0 + (clampBranch (clampArgs s)).reg 6)).reg 5).toNat = _
      rw [reg_put, if_neg (by decide : (5 : Reg) ≠ 0), if_pos rfl, limitReg]
      rfl

theorem clamped_preserves (s : CPU) (n : Nat) (r : Reg) (not5 : r ≠ 5) (not6 : r ≠ 6) :
    (clamped s n).reg r = s.reg r := by
  have args : (clampArgs s).reg r = s.reg r := by
    by_cases zero : r = 0
    · subst r
      rfl
    · simp only [clampArgs, run, List.foldl_cons, List.foldl_nil, Instruction.step, reg_put, reg_advance,
        if_neg zero, if_neg not5, if_neg not6]
  have branch (before : CPU) : (clampBranch before).reg r = before.reg r := by
    unfold clampBranch
    simp only [Instruction.step]
    split <;> rfl
  have step (before : CPU) : (clampTake before).reg r = before.reg r := by
    by_cases zero : r = 0
    · subst r
      rfl
    · simp only [clampTake, Instruction.step, reg_put, reg_advance, if_neg zero, if_neg not5]
  unfold clamped
  split
  · exact (branch _).trans args
  · exact (step _).trans ((branch _).trans args)

end Discv5.PacketDecode.RISCV64
