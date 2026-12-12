import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentGuard

namespace Discv5.MessageDecrypt.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

def sealedHeaderMemory (s : CPU) : Memory :=
  let dst := s.reg 2#5 + 112#64
  (((s.mem.write64 (dst + 16#64) (s.reg 22#5)).write64 dst 1304#64).write64 (dst + 8#64) 24#64)

def copyInstructions : List Instruction :=
  [⟨.addi 5 2 112, 4⟩,
   ⟨.store .double 22 5 16, 4⟩,
   ⟨.addi 17 0 1304, 4⟩,
   ⟨.store .double 17 5 0, 4⟩,
   ⟨.addi 17 0 24, 2⟩,
   ⟨.store .double 17 5 8, 4⟩,
   ⟨.load .double 11 19 8, 4⟩,
   ⟨.add 11 11 19, 2⟩,
   ⟨.add 11 11 21, 2⟩,
   ⟨.addi 10 2 136, 2⟩,
   ⟨.add 12 0 22, 2⟩]

def openInstructions : List Instruction :=
  [⟨.add 10 0 18, 2⟩, ⟨.addi 11 9 16, 4⟩, ⟨.addi 12 2 112, 2⟩,
   ⟨.addi 13 9 528, 4⟩, ⟨.add 14 0 20, 2⟩]

theorem copy_instructions (linked : LinkedImage) :
    (beforeCopy linked).filterMap projectedInstruction = copyInstructions := by
  cases linked <;> decide +kernel

theorem open_instructions (linked : LinkedImage) :
    (beforeOpen linked).filterMap projectedInstruction = openInstructions := by
  cases linked <;> decide +kernel

def copyPreparation (linked : LinkedImage) (s : CPU) : CPU :=
  run ((beforeCopy linked).filterMap projectedInstruction) s

def openPreparation (linked : LinkedImage) (s : CPU) : CPU :=
  run ((beforeOpen linked).filterMap projectedInstruction) s

theorem copy_prepare_fields (linked : LinkedImage) (s : CPU) :
    let out := copyPreparation linked s
    out.pc = s.pc + 34#64 ∧
    out.reg 2#5 = s.reg 2#5 ∧
    out.reg 10#5 = s.reg 2#5 + 136#64 ∧
    out.reg 11#5 = (sealedHeaderMemory s).read64 (s.reg 19#5 + 8#64) + s.reg 19#5 + s.reg 21#5 ∧
    out.reg 12#5 = s.reg 22#5 ∧ out.mem = sealedHeaderMemory s := by
  dsimp only [copyPreparation]
  rw [copy_instructions]
  simp only [run, copyInstructions, List.foldl_cons, List.foldl_nil, Instruction.step,
    reg_advance, reg_put, reg_write, pc_advance, pc_put, pc_write, memory_put, memory_advance, memory_write,
    Width.store, Width.load, reg_zero, sealedHeaderMemory]
  simp [BitVec.add_assoc]

theorem open_prepare_fields (linked : LinkedImage) (s : CPU) :
    let out := openPreparation linked s
    out.pc = s.pc + 14#64 ∧ out.reg 2#5 = s.reg 2#5 ∧
    out.reg 10#5 = s.reg 18#5 ∧ out.reg 11#5 = s.reg 9#5 + 16#64 ∧
    out.reg 12#5 = s.reg 2#5 + 112#64 ∧ out.reg 13#5 = s.reg 9#5 + 528#64 ∧
    out.reg 14#5 = s.reg 20#5 ∧ out.mem = s.mem := by
  dsimp only [openPreparation]
  rw [open_instructions]
  simp only [run, openInstructions, List.foldl_cons, List.foldl_nil, Instruction.step,
    reg_advance, reg_put, pc_advance, pc_put, memory_put, memory_advance, reg_zero]
  simp [BitVec.add_assoc]

theorem copy_prepare_observations (linked : LinkedImage) (s : CPU) :
    Discv5.Reseed.RISCV64.dataTrace ((beforeCopy linked).filterMap projectedInstruction) s =
      [.write (s.reg 2#5 + 128#64) .double, .write (s.reg 2#5 + 112#64) .double,
       .write (s.reg 2#5 + 120#64) .double, .read (s.reg 19#5 + 8#64) .double] := by
  rw [copy_instructions]
  simp only [copyInstructions, Discv5.Reseed.RISCV64.dataTrace, Op.accesses, Instruction.step,
    reg_advance, reg_put, reg_write, memory_put, memory_advance, memory_write, reg_zero]
  simp [BitVec.add_assoc]

theorem open_prepare_observations (linked : LinkedImage) (s : CPU) :
    Discv5.Reseed.RISCV64.dataTrace ((beforeOpen linked).filterMap projectedInstruction) s = [] := by
  rw [open_instructions]
  rfl

#print axioms copy_prepare_fields
#print axioms open_prepare_fields

private def writtenRegister : Op → Option Reg
  | .add d .. | .addw d .. | .and d .. | .or d .. | .xor d .. | .addi d .. |
    .andi d .. | .slli d .. | .srli d .. | .slliw d .. | .srliw d .. | .auipc d .. |
    .load _ d .. => some d
  | _ => none

private theorem step_untouched (s : CPU) (i : Instruction) (r : Reg)
    (apart : writtenRegister i.op ≠ some r) : (i.step s).reg r = s.reg r := by
  rcases i with ⟨op, width⟩
  by_cases nz : r = 0
  · subst r
    exact reg_zero _
  cases op
  case neg.branch test x y imm =>
    change (if test.taken (s.reg x) (s.reg y) then { s with pc := s.pc + imm } else s.advance width).reg r = _
    split <;> rfl
  all_goals
    first
    | rfl
    | simp only [Instruction.step, reg_put, reg_write, reg_advance, if_neg nz]
      split
      next eq => exact False.elim (apart (congrArg some eq.symm))
      next _ => rfl

private theorem run_untouched (s : CPU) (is : List Instruction) (r : Reg)
    (apart : ∀ i ∈ is, writtenRegister i.op ≠ some r) : (run is s).reg r = s.reg r := by
  induction is generalizing s with
  | nil => rfl
  | cons i tail ih =>
    change (run tail (i.step s)).reg r = s.reg r
    exact (ih (i.step s) fun j hit => apart j (List.mem_cons_of_mem i hit)).trans
      (step_untouched s i r (apart i List.mem_cons_self))

theorem copy_prep_keeps_registers (linked : LinkedImage) (s : CPU) (r : Reg)
    (p5 : r ≠ 5) (p10 : r ≠ 10) (p11 : r ≠ 11) (p12 : r ≠ 12) (p17 : r ≠ 17) :
    (copyPreparation linked s).reg r = s.reg r := by
  unfold copyPreparation
  rw [copy_instructions]
  apply run_untouched
  intro i hit
  simp only [copyInstructions, List.mem_cons, List.not_mem_nil, or_false] at hit
  repeat' rcases hit with rfl | hit
  all_goals
    simp only [writtenRegister]
    first | (intro h; contradiction) | exact fun h => p5 (Option.some.inj h).symm |
      exact fun h => p10 (Option.some.inj h).symm | exact fun h => p11 (Option.some.inj h).symm |
      exact fun h => p12 (Option.some.inj h).symm | exact fun h => p17 (Option.some.inj h).symm

theorem open_prep_keeps_registers (linked : LinkedImage) (s : CPU) (r : Reg)
    (p10 : r ≠ 10) (p11 : r ≠ 11) (p12 : r ≠ 12) (p13 : r ≠ 13) (p14 : r ≠ 14) :
    (openPreparation linked s).reg r = s.reg r := by
  unfold openPreparation
  rw [open_instructions]
  apply run_untouched
  intro i hit
  simp only [openInstructions, List.mem_cons, List.not_mem_nil, or_false] at hit
  repeat' rcases hit with rfl | hit
  all_goals
    simp only [writtenRegister]
    first | exact fun h => p10 (Option.some.inj h).symm | exact fun h => p11 (Option.some.inj h).symm |
      exact fun h => p12 (Option.some.inj h).symm | exact fun h => p13 (Option.some.inj h).symm |
      exact fun h => p14 (Option.some.inj h).symm

theorem entered_preserves_register (linked : LinkedImage) (kind : Target) (s : CPU) (r : Reg)
    (notLink : r ≠ 1) : (enteredState linked kind s).reg r = s.reg r := by
  have h : (enteredState linked kind s).reg r = (s.put 1 (resumePC linked kind)).reg r := rfl
  rw [h, reg_put]
  by_cases zero : r = 0
  · subst r; rfl
  · simp only [if_neg zero, if_neg notLink]
end Discv5.MessageDecrypt.RISCV64
