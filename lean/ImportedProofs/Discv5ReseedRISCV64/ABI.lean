import ImportedProofs.Discv5ReseedRISCV64.Restore
import ImportedProofs.Discv5ReseedRISCV64.Prefix

namespace Discv5.Reseed.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000
attribute [local irreducible] saveLocations

theorem restore_reg_keeps (stack : Addr) (mem : Memory) (reg : Reg) (live : reg ≠ 0)
    (locations : List (Reg × Nat)) (state input : CPU)
    (known : state.reg reg = input.reg reg ∨ ∃ u ∈ locations, u.1 = reg)
    (slots : ∀ u ∈ locations, mem.read64 (stack + BitVec.ofNat 64 u.2) = input.reg u.1) :
    (locations.foldl (restoreRegister stack mem) state).reg reg = input.reg reg := by
  induction locations generalizing state with
  | nil =>
    rcases known with good | ⟨x,no,_⟩
    · exact good
    · exact False.elim (List.not_mem_nil no)
  | cons one tail ih =>
    simp only [List.foldl_cons]
    apply ih _ ?_ (fun slot h => slots slot (List.mem_cons_of_mem _ h))
    by_cases same : reg = one.1
    · left
      simp only [restoreRegister, reg_advance, reg_put, if_neg live, if_pos same]
      exact (slots one List.mem_cons_self).trans (congrArg input.reg same.symm)
    · have unchanged : (restoreRegister stack mem state one).reg reg = state.reg reg := by
        simp only [restoreRegister, reg_advance, reg_put, if_neg live, if_neg same]
      rcases known with equal | ⟨slot,seen,targets⟩
      · exact .inl (unchanged.trans equal)
      · rcases List.mem_cons.mp seen with eq | later
        · subst slot
          exact False.elim (same targets.symm)
        · exact .inr ⟨slot,later,targets⟩

theorem return_alignment (a : Addr) (even : a.toNat % 2 = 0) :
    a &&& ~~~(1 : Addr) = a := by
  have bit0 : a &&& (1 : Addr) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change a.toNat &&& (2^1-1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact even
  have ones : (1 : Addr) ||| ~~~(1 : Addr) = BitVec.allOnes 64 := by decide
  calc
    a &&& ~~~(1 : Addr) = (a &&& (1 : Addr)) ||| (a &&& ~~~(1 : Addr)) := by
      rw [bit0]
      exact BitVec.zero_or.symm
    _ = a &&& ((1 : Addr) ||| ~~~(1 : Addr)) := BitVec.and_or_distrib_left.symm
    _ = a := by rw [ones, BitVec.and_allOnes]

theorem restore_abi (before s : CPU)
    (stack : s.reg 2 = frame before)
    (returnEven : (before.reg 1).toNat % 2 = 0)
    (slots : ∀ u ∈ saveLocations, s.mem.read64 (frame before + BitVec.ofNat 64 u.2) = before.reg u.1) :
    (run restoreOps s).pc = before.reg 1 ∧ (run restoreOps s).reg 2 = before.reg 2 ∧
      (∀ u ∈ saveLocations, u.1 ≠ 0 → (run restoreOps s).reg u.1 = before.reg u.1) ∧
      (run restoreOps s).mem = s.mem := by
  let saved := saveLocations.foldl (restoreRegister (s.reg 2) s.mem) s
  have regStack : saved.reg 2 = before.reg 2 - 208#64 := by
    change saved.reg 2 = frame before
    rw [← stack]
    have same (l : List (Reg × Nat)) (start : CPU)
        (kept : ∀ a ∈ l, a.1 ≠ (2 : Reg)) :
        (l.foldl (restoreRegister (s.reg 2) s.mem) start).reg 2 = start.reg 2 := by
      induction l generalizing start with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.foldl_cons]
        rw [ih _ (fun a h => kept a (List.mem_cons_of_mem _ h))]
        simp only [restoreRegister, reg_advance, reg_put, if_neg (show (2 : Reg) ≠ 0 from by decide),
          if_neg (Ne.symm (kept hd List.mem_cons_self))]
    exact same _ _ restores_stack_not_written
  have values (u : Reg × Nat) (member : u ∈ saveLocations) (live : u.1 ≠ 0) :
      saved.reg u.1 = before.reg u.1 :=
    restore_reg_keeps _ _ _ live _ s before (.inr ⟨u,member,rfl⟩) (by simpa only [stack] using slots)
  have ra : saved.reg 1 = before.reg 1 := by
    have member : (1#5,0) ∈ saveLocations := by decide +kernel
    exact values _ member (by decide)
  have mem : saved.mem = s.mem := by
    have preserve (l : List (Reg × Nat)) (o : CPU) :
        (l.foldl (restoreRegister (s.reg 2) s.mem) o).mem = o.mem := by
      induction l generalizing o with
      | nil => rfl
      | cons hd tl ih => exact (ih _).trans rfl
    exact preserve _ _
  rw [restore_words_then_return s restores_stack_not_written]
  let result := (⟨.ret,2⟩ : Instruction).step ((⟨.addi 2 2 208,2⟩ : Instruction).step saved)
  change result.pc = before.reg 1 ∧ result.reg 2 = before.reg 2 ∧
    (∀ u ∈ saveLocations, u.1 ≠ 0 → result.reg u.1 = before.reg u.1) ∧ saved.mem = s.mem
  refine ⟨?_, ?_, ?_,mem⟩
  · change (((⟨.addi 2 2 208, 2⟩ : Instruction).step saved).reg 1 &&& ~~~(1 : Addr)) = _
    simp (config := {decide := true}) only [Instruction.step, reg_put, reg_advance, if_false, ra]
    exact return_alignment _ returnEven
  · change ((⟨.addi 2 2 208, 2⟩ : Instruction).step saved).reg 2 = before.reg 2
    simp (config := {decide := true}) only [Instruction.step, reg_advance, reg_put, if_true,
      if_false, regStack]
    exact BitVec.sub_add_cancel _ _
  · intro u member live
    change ((⟨.addi 2 2 208, 2⟩ : Instruction).step saved).reg u.1 = before.reg u.1
    have notStack := restores_stack_not_written u member
    simpa only [Instruction.step, reg_advance, reg_put, if_neg live, if_neg notStack] using values u member live

end Discv5.Reseed.RISCV64
