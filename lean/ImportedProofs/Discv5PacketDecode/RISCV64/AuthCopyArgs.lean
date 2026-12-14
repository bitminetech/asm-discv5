import ImportedProofs.Discv5PacketDecode.RISCV64.AuthDispatch

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 22000
set_option maxHeartbeats 5000000

inductive AuthCopyStage where
  | message | who | sender | signature | ephemeral
  deriving DecidableEq

def AuthCopyStage.start : AuthCopyStage → Nat
  | .message => 364 | .who => 392 | .sender => 474 | .signature => 488 | .ephemeral => 504

def AuthCopyStage.stop : AuthCopyStage → Nat
  | .message => 374 | .who => 400 | .sender => 484 | .signature => 500 | .ephemeral => 516

def AuthCopyStage.fields : AuthCopyStage → BitVec 64 × BitVec 64 × BitVec 64
  | .message | .sender => (40, 0, 32)
  | .who => (72, 0, 16)
  | .signature => (96, 34, 64)
  | .ephemeral => (160, 98, 33)

def AuthCopyStage.block : AuthCopyStage → List Site
  | .message => (sites5.drop 12).take 3
  | .who => (sites6.drop 1).take 3
  | .sender => (sites7.drop 4).take 3
  | .signature => (sites7.drop 8).take 3
  | .ephemeral => (sites7.drop 12).take 3

def AuthCopyStage.ops (stage : AuthCopyStage) : List Instruction :=
  let (destination, offset, count) := stage.fields
  [⟨.addi 10 19 destination, 4⟩,
   if offset = 0#64 then ⟨.add 11 0 22, 2⟩ else ⟨.addi 11 22 offset, 4⟩,
   ⟨.addi 12 0 count, if stage = .who then 2 else 4⟩]

def AuthCopyStage.args (stage : AuthCopyStage) (s : CPU) : CPU := run stage.ops s

theorem auth_copy_shape (stage : AuthCopyStage) (s : CPU) :
    (stage.args s).reg 10 = s.reg 19 + stage.fields.1 ∧
    (stage.args s).reg 11 = s.reg 22 + stage.fields.2.1 ∧
    (stage.args s).reg 12 = stage.fields.2.2 ∧
    (stage.args s).mem = s.mem ∧
    ∀ r, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → (stage.args s).reg r = s.reg r := by
  cases stage <;>
    simp (config := {decide := true}) [AuthCopyStage.args, AuthCopyStage.ops, AuthCopyStage.fields,
      run, Instruction.step, reg_put, reg_advance, memory_put, memory_advance] <;> aesop

private theorem auth_copy_members (stage : AuthCopyStage) (linked : LinkedImage) :
    ∀ site ∈ stage.block, site ∈ sites linked := by
  intro site h
  cases stage
  all_goals
    have mem := List.mem_of_mem_drop (List.mem_of_mem_take h)
    unfold sites
    simp only [List.mem_append]
    tauto

theorem auth_copy_executed (stage : AuthCopyStage) {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + BitVec.ofNat 64 stage.start)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (exec : s.mem.canExec (linkedAddress linked) fetchExtent = true) :
    LogicalLocalPath linked (linkedAddress linked) s stage.block (stage.args s) ∧
      (stage.args s).pc = linkedAddress linked + BitVec.ofNat 64 stage.stop := by
  have order : linearSpans stage.start stage.block stage.stop := by cases stage <;> decide +kernel
  have code : stage.block.filterMap projectedInstruction = stage.ops := by cases stage <;> decide +kernel
  have grants : ∀ action ∈ Discv5.Reseed.RISCV64.dataTrace
      (stage.block.filterMap projectedInstruction) s, action.permitted s.mem = true := by
    rw [code]
    cases stage <;> exact fun _ h => False.elim (List.not_mem_nil h)
  have path := (LinearMemory.of_trace order loaded exec grants).replay order (auth_copy_members stage linked)
    (image_fits linked) (image_aligned linked) pc
  rw [code] at path
  exact path

end Discv5.PacketDecode.RISCV64
