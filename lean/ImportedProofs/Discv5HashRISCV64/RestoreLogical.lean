import ImportedProofs.Discv5HashRISCV64.PrefixAccess
import ImportedProofs.Discv5ReseedRISCV64.ABI

namespace Discv5.Hash.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (restoreInstruction restoreRegister restore_words run_cons
  stack_restore_trace restore_reg_keeps return_alignment)

set_option maxHeartbeats 3500000
set_option maxRecDepth 1000000

theorem restores_stack_not_written :
    ∀ a ∈ saveLocations, a.1 ≠ (2 : Reg) := by decide +kernel

theorem restores_return_complete (which : LinkedImage) :
    let final := siteAt which 45
    final ∈ sites which ∧ final.offset = 100 ∧ scalarOp final.instr = some .ret ∧
      validOperands .ret = true := by
  exact ⟨site_mem which 45, by cases which <;> rfl, by cases which <;> rfl, rfl⟩

theorem restorePrefixOps (which : LinkedImage) :
    ((endBlock which).take 14).filterMap projectedInstruction =
      saveLocations.map restoreInstruction ++ [⟨.addi 2 2 448, 2⟩] := by cases which <;> rfl

theorem restore_prefix_memory (which : LinkedImage) (s : CPU) :
    (run (((endBlock which).take 14).filterMap projectedInstruction) s).mem = s.mem := by
  rw [restorePrefixOps which, Crypto.RISCV64.run_append]
  have go (l : List (Reg × Nat)) (s : CPU) :
      (run (l.map restoreInstruction) s).mem = s.mem := by
    induction l generalizing s with
    | nil => rfl
    | cons a tail ih =>
      rw [List.map_cons, run_cons, ih]
      rfl
  simp only [run_cons, show (∀ t : CPU, run [] t = t) from fun _ => rfl, Instruction.step, memory_put, memory_advance]
  exact go _ _

theorem restore_prefix_permissions (which : LinkedImage) {s : CPU}
    (aligned : (s.reg 2).toNat % 16 = 0)
    (granted : ∀ a ∈ saveLocations,
      s.mem.canRead (s.reg 2 + BitVec.ofNat 64 a.2) 8 = true) :
    ∀ e ∈ Discv5.Reseed.RISCV64.dataTrace (((endBlock which).take 14).filterMap projectedInstruction) s,
      e.permitted s.mem = true := by
  rw [restorePrefixOps which, Discv5.Reseed.RISCV64.dataTrace_append, stack_restore_trace _ _ restores_stack_not_written]
  change ∀ e ∈ (saveLocations.map (fun slot => Access.read (s.reg 2 + BitVec.ofNat 64 slot.2) .double)) ++ [],
    e.permitted s.mem = true
  intro e member
  rw [List.append_nil] at member
  obtain ⟨slot, saved, rfl⟩ := List.mem_map.mp member
  have legal : ∀ a ∈ saveLocations, a.2 < 2^64 ∧ a.2 % 8 = 0 := by decide +kernel
  obtain ⟨small, align⟩ := legal slot saved
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, granted slot saved⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  omega


def restoreOps (linked : LinkedImage) : List Instruction :=
  (endBlock linked).filterMap projectedInstruction

def restored (linked : LinkedImage) (s : CPU) : CPU := run (restoreOps linked) s

theorem restore_opcodes (linked : LinkedImage) :
    restoreOps linked = saveLocations.map restoreInstruction ++ [⟨.addi 2 2 448,2⟩,⟨.ret,2⟩] := by
  cases linked <;> rfl

theorem restore_words_then_return (linked : LinkedImage) (s : CPU) :
    restored linked s = (⟨.ret,2⟩ : Instruction).step
      ((⟨.addi 2 2 448,2⟩ : Instruction).step
        (saveLocations.foldl (restoreRegister (s.reg 2) s.mem) s)) := by
  rw [restored, restore_opcodes, Crypto.RISCV64.run_append, restore_words s saveLocations restores_stack_not_written]
  rfl

attribute [local irreducible] saveLocations restored

theorem restore_abi (linked : LinkedImage) (before s : CPU)
    (stack : s.reg 2 = wrapperFrame before)
    (returnEven : (before.reg 1).toNat % 2 = 0)
    (slots : ∀ u ∈ saveLocations, s.mem.read64 (wrapperFrame before + BitVec.ofNat 64 u.2) = before.reg u.1) :
    (restored linked s).pc = before.reg 1 ∧ (restored linked s).reg 2 = before.reg 2 ∧
      (∀ u ∈ saveLocations, u.1 ≠ 0 → (restored linked s).reg u.1 = before.reg u.1) ∧
      (restored linked s).mem = s.mem := by
  let saved := saveLocations.foldl (restoreRegister (s.reg 2) s.mem) s
  have regStack : saved.reg 2 = before.reg 2 - 448#64 := by
    change saved.reg 2 = wrapperFrame before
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
  rw [restore_words_then_return linked s]
  let result := (⟨.ret,2⟩ : Instruction).step ((⟨.addi 2 2 448,2⟩ : Instruction).step saved)
  change result.pc = before.reg 1 ∧ result.reg 2 = before.reg 2 ∧
    (∀ u ∈ saveLocations, u.1 ≠ 0 → result.reg u.1 = before.reg u.1) ∧ saved.mem = s.mem
  refine ⟨?_, ?_, ?_,mem⟩
  · change (((⟨.addi 2 2 448, 2⟩ : Instruction).step saved).reg 1 &&& ~~~(1 : Addr)) = _
    simp (config := {decide := true}) only [Instruction.step, reg_put, reg_advance, if_false, ra]
    exact return_alignment _ returnEven
  · change ((⟨.addi 2 2 448, 2⟩ : Instruction).step saved).reg 2 = before.reg 2
    simp (config := {decide := true}) only [Instruction.step, reg_advance, reg_put, if_true,
      if_false, regStack]
    exact BitVec.sub_add_cancel _ _
  · intro u member live
    change ((⟨.addi 2 2 448, 2⟩ : Instruction).step saved).reg u.1 = before.reg u.1
    have notStack := restores_stack_not_written u member
    simpa only [Instruction.step, reg_advance, reg_put, if_neg live, if_neg notStack] using values u member live


end Discv5.Hash.RISCV64
