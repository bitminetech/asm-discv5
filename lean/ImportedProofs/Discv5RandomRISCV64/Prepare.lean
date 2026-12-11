import ImportedProofs.Discv5RandomRISCV64.Frame
import ImportedProofs.Discv5ReseedRISCV64.Payload

namespace Discv5.Random.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (keyOps key_effect copyWord copyWord_register)

set_option maxRecDepth 1000000
set_option maxHeartbeats 8500000

def headerOps : List Instruction :=
  [⟨.addi 5 0 64,4⟩,⟨.store .double 5 2 112,2⟩,
   ⟨.addi 5 0 24,2⟩,⟨.store .double 5 2 120,2⟩,
   ⟨.addi 5 0 40,4⟩,⟨.store .double 5 2 128,2⟩]

def counterOps : List Instruction :=
  [⟨.load .double 5 9 144,4⟩,⟨.store .double 5 2 168,2⟩,
   ⟨.addi 5 5 1,2⟩,⟨.store .double 5 9 144,4⟩]

def shaArgumentOps : List Instruction :=
  [⟨.addi 10 2 112,2⟩,⟨.addi 11 2 176,2⟩]

theorem prepare_instructions (linked : LinkedImage) :
    (prepareBlock linked).filterMap projectedInstruction = headerOps ++ keyOps ++ counterOps ++ shaArgumentOps := by
  cases linked <;> decide +kernel

set_option linter.unusedSimpArgs false in
theorem header_memory (s : CPU) :
    (run headerOps s).mem =
      ((s.mem.write64 (s.reg 2 + 112#64) 64#64).write64 (s.reg 2 + 120#64) 24#64).write64
        (s.reg 2 + 128#64) 40#64 := by
  simp (config := {decide := true}) only [headerOps,run,List.foldl_cons,List.foldl_nil,Instruction.step,reg_advance,reg_put,
    reg_zero,reg_write,memory_put,memory_advance,Width.store,BitVec.zero_add,if_false,if_true,
    show ∀ (s : CPU) (m : Memory), (s.write m).mem = m from fun _ _ => rfl]
  rfl

def afterHeader (s : CPU) : CPU := run headerOps s

set_option linter.unusedSimpArgs false in
theorem header_registers (s : CPU) (r : Reg) (live : r ≠ 0) (kept : r ≠ 5) :
    (afterHeader s).reg r = s.reg r := by
  change r ≠ 0#5 at live
  change r ≠ 5#5 at kept
  simp (config := {decide := true}) [afterHeader,headerOps,run,Instruction.step,reg_advance,reg_put,
    reg_write,if_neg live,if_neg kept]

set_option linter.unusedSimpArgs false in
theorem counter_memory (s : CPU) :
    let old := s.mem.read64 (s.reg 9 + 144#64)
    (run counterOps s).mem = (s.mem.write64 (s.reg 2 + 168#64) old).write64
      (s.reg 9 + 144#64) (old + 1#64) := by
  simp (config := {decide := true}) only [counterOps,run,List.foldl_cons,List.foldl_nil,Instruction.step,reg_advance,reg_put,
    reg_zero,reg_write,memory_put,memory_advance,Width.store,BitVec.zero_add,if_false,if_true,
    show ∀ (s : CPU) (m : Memory), (s.write m).mem = m from fun _ _ => rfl,Width.load]
  rfl

set_option linter.unusedSimpArgs false in
theorem counter_registers (s : CPU) (r : Reg) (live : r ≠ 0) (kept : r ≠ 5) :
    (run counterOps s).reg r = s.reg r := by
  change r ≠ 0#5 at live
  change r ≠ 5#5 at kept
  simp (config := {decide := true}) [counterOps,run,Instruction.step,reg_advance,reg_put,
    reg_write,if_neg live,if_neg kept]

set_option linter.unusedSimpArgs false in
theorem sha_arguments (s : CPU) :
    (run shaArgumentOps s).reg 10 = s.reg 2 + 112#64 ∧
    (run shaArgumentOps s).reg 11 = s.reg 2 + 176#64 ∧
    (run shaArgumentOps s).mem = s.mem := by
  simp (config := {decide := true}) [shaArgumentOps,run,Instruction.step,reg_advance,reg_put,
    memory_put,memory_advance]

set_option linter.unusedSimpArgs false in
theorem header_accesses (s : CPU) :
    Discv5.Reseed.RISCV64.dataTrace headerOps s = [.write (s.reg 2 + 112#64) .double,
      .write (s.reg 2 + 120#64) .double,.write (s.reg 2 + 128#64) .double] := by
  simp (config := {decide := true}) only [headerOps,Discv5.Reseed.RISCV64.dataTrace,Op.accesses,Instruction.step,
    Width.store,reg_put,reg_advance,reg_write,reg_zero,List.nil_append,List.cons_append,if_false,if_true]
  rfl

set_option linter.unusedSimpArgs false in
theorem counter_accesses (s : CPU) :
    Discv5.Reseed.RISCV64.dataTrace counterOps s = [.read (s.reg 9 + 144#64) .double,
      .write (s.reg 2 + 168#64) .double,.write (s.reg 9 + 144#64) .double] := by
  simp (config := {decide := true}) only [counterOps,Discv5.Reseed.RISCV64.dataTrace,Op.accesses,Instruction.step,
    Width.store,Width.load,reg_put,reg_advance,reg_write,reg_zero,List.nil_append,List.cons_append,if_false,if_true]
  rfl

def prepareAccesses (s : CPU) : List Access :=
  [.write (s.reg 2 + 112#64) .double,.write (s.reg 2 + 120#64) .double,
   .write (s.reg 2 + 128#64) .double] ++
  [0,8,16,24].flatMap (Discv5.Reseed.RISCV64.keyAccess (s.reg 2) (s.reg 9)) ++
  [.read (s.reg 9 + 144#64) .double,.write (s.reg 2 + 168#64) .double,
   .write (s.reg 9 + 144#64) .double]

theorem prepare_accesses (linked : LinkedImage) (s : CPU) :
    Discv5.Reseed.RISCV64.dataTrace ((prepareBlock linked).filterMap projectedInstruction) s = prepareAccesses s := by
  rw [prepare_instructions,Discv5.Reseed.RISCV64.dataTrace_append,Discv5.Reseed.RISCV64.dataTrace_append,Discv5.Reseed.RISCV64.dataTrace_append,
    header_accesses,Discv5.Reseed.RISCV64.key_trace,counter_accesses,Discv5.Reseed.RISCV64.run_append]
  have arguments (t : CPU) : Discv5.Reseed.RISCV64.dataTrace shaArgumentOps t = [] := rfl
  rw [arguments,List.append_nil]
  change _ = prepareAccesses s
  rw [Discv5.Reseed.RISCV64.reg_key _ 2 (by decide) (by decide),
    Discv5.Reseed.RISCV64.reg_key _ 9 (by decide) (by decide)]
  have sp : (run headerOps s).reg 2 = s.reg 2 := header_registers s 2 (by decide) (by decide)
  have crypt : (run headerOps s).reg 9 = s.reg 9 := header_registers s 9 (by decide) (by decide)
  rw [sp,crypt]
  rfl

end Discv5.Random.RISCV64
