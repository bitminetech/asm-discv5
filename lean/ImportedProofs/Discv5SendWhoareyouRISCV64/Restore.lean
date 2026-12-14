import ImportedProofs.Discv5SendWhoareyouRISCV64.Fragments
import ImportedProofs.Discv5ReseedRISCV64.ABI

namespace Discv5.SendWhoareyou.RISCV64

open Crypto.RISCV64
open Discv5.Reseed.RISCV64
  (saveLocations restoreInstruction restoreRegister restore_words restores_stack_not_written
   restore_reg_keeps return_alignment)

set_option maxRecDepth 20000
set_option maxHeartbeats 300000
attribute [local irreducible] Arm64.Memory.read64 restoreRegister

private def asLocal (i : Instruction) : Crypto.AES128CTR.RISCV64.Op :=
  .core (.core (.core (.scalar i)))

private def restoreCode : List Instruction :=
  saveLocations.map restoreInstruction ++ [⟨.addi 2 2 112, 2⟩, ⟨.ret, 2⟩]

private theorem run_local (ops : List Instruction) (s : CPU) :
    (ops.map asLocal).foldl (fun t op => op.step t) s = run ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons h tail ih => exact ih (h.step s)

theorem return_words {original current : CPU}
    (stack : current.reg 2 = original.reg 2 - 112#64)
    (returnEven : (original.reg 1).toNat % 2 = 0)
    (words : ∀ u ∈ saveLocations, current.mem.read64 (current.reg 2 + BitVec.ofNat 64 u.2) = original.reg u.1) :
    let out := Fragment.leave.run current
    out.pc = original.reg 1 ∧ out.reg 2 = original.reg 2 ∧
      (∀ u ∈ saveLocations, u.1 ≠ 0 → out.reg u.1 = original.reg u.1) ∧ out.mem = current.mem := by
  have code : Fragment.leave.code = restoreCode.map asLocal := rfl
  dsimp only [Fragment.run]
  rw [code, run_local, restoreCode, run_append, restore_words _ _ restores_stack_not_written]
  let restored := saveLocations.foldl (restoreRegister (current.reg 2) current.mem) current
  let added := (⟨.addi 2 2 112, 2⟩ : Instruction).step restored
  let out := (⟨.ret, 2⟩ : Instruction).step added
  have slot (u : Reg × Nat) (member : u ∈ saveLocations) (live : u.1 ≠ 0) :
      restored.reg u.1 = original.reg u.1 :=
    restore_reg_keeps _ _ _ live _ current original (.inr ⟨u, member, rfl⟩) words
  have regStack : restored.reg 2 = current.reg 2 := by
    have unchanged (l : List (Reg × Nat)) (t : CPU) (safe : ∀ a ∈ l, a.1 ≠ (2 : Reg)) :
        (l.foldl (restoreRegister (current.reg 2) current.mem) t).reg 2 = t.reg 2 := by
      induction l generalizing t with
      | nil => rfl
      | cons hd tl ih =>
        simp only [List.foldl_cons]
        rw [ih _ (fun u h => safe u (List.mem_cons_of_mem _ h))]
        simp only [restoreRegister, reg_advance, reg_put, if_neg (show (2 : Reg) ≠ 0 from by decide),
          if_neg (Ne.symm (safe hd List.mem_cons_self))]
    exact unchanged _ _ restores_stack_not_written
  have regLink : restored.reg 1 = original.reg 1 :=
    slot (1#5, 0) (by decide +kernel) (by decide)
  have mem : restored.mem = current.mem := by
    have unchanged (l : List (Reg × Nat)) (t : CPU) :
        (l.foldl (restoreRegister (current.reg 2) current.mem) t).mem = t.mem := by
      induction l generalizing t with
      | nil => rfl
      | cons hd tl ih =>
        exact (ih _).trans (by unfold restoreRegister; rfl)
    exact unchanged _ _
  change out.pc = original.reg 1 ∧ out.reg 2 = original.reg 2 ∧
    (∀ u ∈ saveLocations, u.1 ≠ 0 → out.reg u.1 = original.reg u.1) ∧ restored.mem = current.mem
  refine ⟨?_, ?_, ?_, mem⟩
  · change added.reg 1 &&& ~~~(1 : Addr) = _
    simp (config := {decide := true}) only [added, Instruction.step, reg_put, reg_advance, if_false]
    rw [regLink]
    exact return_alignment _ returnEven
  · change added.reg 2 = _
    simp (config := {decide := true}) only [added, Instruction.step, reg_put, reg_advance, if_true,
      if_false, regStack, stack]
    exact BitVec.sub_add_cancel _ _
  · intro u member live
    change added.reg u.1 = _
    simpa only [added, Instruction.step, reg_put, reg_advance, if_neg live,
      if_neg (restores_stack_not_written u member)] using slot u member live

end Discv5.SendWhoareyou.RISCV64
