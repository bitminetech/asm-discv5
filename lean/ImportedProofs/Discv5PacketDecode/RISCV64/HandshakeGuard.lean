import ImportedProofs.Discv5PacketDecode.RISCV64.RecordCopyArgs

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

def handshakePrefixSites : List Site := [sites6[12], sites6[13]]
def minimumHandshake (s : CPU) : CPU :=
  run [⟨.addi 17 0 131, 4⟩, ⟨.branch .ltu 24 17 110, 4⟩] s

theorem minimum_handshake_executed {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 426#64)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (exec : s.mem.canExec (linkedAddress linked) fetchExtent = true) :
    LogicalLocalPath linked (linkedAddress linked) s handshakePrefixSites (minimumHandshake s) ∧
    (minimumHandshake s).pc = linkedAddress linked +
      (if (s.reg 24#5).toNat < 131 then 540#64 else 434#64) ∧
    (minimumHandshake s).mem = s.mem := by
  let setup : CPU := (⟨.addi 17 0 131, 4⟩ : Instruction).step s
  have setupPath := local_step (linked := linked) (offset := 426) (site := sites6[12])
    (op := .addi 17 0 131) (by cases linked <;> rfl) rfl (by decide +kernel) pc loaded exec
    (fun _ h => False.elim (List.not_mem_nil h))
  have next : setup.pc = linkedAddress linked + 430#64 := by
    change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have branchPath := local_step (linked := linked) (offset := 430) (site := sites6[13])
    (op := .branch .ltu 24 17 110) (by cases linked <;> rfl) rfl (by decide +kernel) next loaded exec
    (fun _ h => False.elim (List.not_mem_nil h))
  refine ⟨setupPath.append branchPath, ?_⟩
  simp (config := {decide := true}) [minimumHandshake, run, Instruction.step, Branch.taken,
    BitVec.ult_eq_decide, reg_put, reg_advance, show s.reg 0#5 = 0#64 from rfl]
  by_cases small : (s.reg 24#5).toNat < 131 <;>
    simp [small, pc, CPU.advance, BitVec.add_assoc]

inductive HandshakeSize where
  | signature | ephemeral
  deriving DecidableEq

def HandshakeSize.start : HandshakeSize → Nat
  | .signature => 434 | .ephemeral => 446

def HandshakeSize.offset : HandshakeSize → BitVec 64
  | .signature => 32 | .ephemeral => 33

def HandshakeSize.expected : HandshakeSize → BitVec 64
  | .signature => 64 | .ephemeral => 33

def HandshakeSize.siteIndex : HandshakeSize → Nat
  | .signature => 14 | .ephemeral => 17

def HandshakeSize.delta : HandshakeSize → BitVec 64
  | .signature => 98 | .ephemeral => 86

def HandshakeSize.fetch (kind : HandshakeSize) : Instruction :=
  ⟨.load .byte 5 22 kind.offset, 4⟩
def HandshakeSize.setExpected (kind : HandshakeSize) : Instruction :=
  ⟨.addi 17 0 kind.expected, 4⟩
def HandshakeSize.branch (kind : HandshakeSize) : Instruction :=
  ⟨.branch .ne 5 17 kind.delta, 4⟩
def HandshakeSize.block (kind : HandshakeSize) : List Site := (sites6.drop kind.siteIndex).take 3

def checkHandshakeSize (kind : HandshakeSize) (s : CPU) : CPU :=
  run [kind.fetch, kind.setExpected, kind.branch] s

theorem handshake_size_executed (kind : HandshakeSize) {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + BitVec.ofNat 64 kind.start)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (exec : s.mem.canExec (linkedAddress linked) fetchExtent = true)
    (read : (Access.read (s.reg 22 + kind.offset) .byte).permitted s.mem = true) :
    LogicalLocalPath linked (linkedAddress linked) s kind.block (checkHandshakeSize kind s) ∧
    (checkHandshakeSize kind s).pc = linkedAddress linked +
      (if (s.mem.read8 (s.reg 22 + kind.offset)).zeroExtend 64 = kind.expected
        then BitVec.ofNat 64 (kind.start + 12) else 540#64) ∧
    (checkHandshakeSize kind s).mem = s.mem := by
  have take : linearSpans kind.start (kind.block.take 2) (kind.start+8) := by cases kind <;> decide +kernel
  have code : (kind.block.take 2).filterMap projectedInstruction = [kind.fetch, kind.setExpected] := by
    cases kind <;> decide +kernel
  have members : ∀ site ∈ kind.block.take 2, site ∈ sites linked := by
    intro site h
    have mem : site ∈ sites6 := List.mem_of_mem_drop (List.mem_of_mem_take (List.mem_of_mem_take h))
    unfold sites
    simp only [List.mem_append]
    tauto
  have grants : ∀ action ∈ Discv5.Reseed.RISCV64.dataTrace
      ((kind.block.take 2).filterMap projectedInstruction) s, action.permitted s.mem = true := by
    rw [code]
    intro action h
    simp [Discv5.Reseed.RISCV64.dataTrace, HandshakeSize.fetch, HandshakeSize.setExpected,
      Op.accesses] at h
    exact h.symm ▸ read
  have path := (LinearMemory.of_trace take loaded exec grants).replay take members
    (image_fits linked) (image_aligned linked) pc
  rw [code] at path
  let before := run [kind.fetch, kind.setExpected] s
  let branchSite := sites6[kind.siteIndex + 2]'(by cases kind <;> decide)
  have lookup : siteAt linked (kind.start + 8) = some branchSite := by cases kind <;> cases linked <;> rfl
  have project : scalarOp branchSite.instr = some kind.branch.op := by cases kind <;> rfl
  have valid : validOperands kind.branch.op = true := by cases kind <;> decide +kernel
  have width : branchSite.encoding.width = kind.branch.bytes := by cases kind <;> rfl
  have tail := local_step lookup project valid path.2
    (show WrapperLoaded linked (linkedAddress linked) before.mem from loaded)
    (show before.mem.canExec (linkedAddress linked) fetchExtent = true from exec)
    (fun _ h => False.elim (List.not_mem_nil h))
  rw [width] at tail
  have whole : kind.block.take 2 ++ [branchSite] = kind.block := by cases kind <;> rfl
  have full := path.1.append tail
  rw [whole] at full
  refine ⟨full, ?_⟩
  cases kind <;>
    simp (config := {decide := true}) [checkHandshakeSize, run, HandshakeSize.fetch, HandshakeSize.setExpected,
      HandshakeSize.branch, HandshakeSize.start, HandshakeSize.delta, HandshakeSize.offset,
      HandshakeSize.expected, Instruction.step, Branch.taken, Width.load, reg_put, reg_advance,
      memory_put, memory_advance]
  all_goals split <;> simp [CPU.advance, BitVec.add_assoc, HandshakeSize.start, *]

def recordLimitOps : List Instruction := [⟨.addi 5 24 (-131), 4⟩, ⟨.addi 17 0 300, 4⟩]
def recordLimitBranch : Instruction := ⟨.branch .ltu 17 5 74, 4⟩
def recordLimit (s : CPU) : CPU := recordLimitBranch.step (run recordLimitOps s)

theorem record_limit_executed {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 458#64)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (exec : s.mem.canExec (linkedAddress linked) fetchExtent = true) :
    LogicalLocalPath linked (linkedAddress linked) s (sites7.take 3) (recordLimit s) ∧
    (recordLimit s).pc = linkedAddress linked +
      (if 300 < (s.reg 24#5 - 131#64).toNat then 540#64 else 470#64) ∧
    (recordLimit s).reg 5 = s.reg 24#5 - 131#64 ∧ (recordLimit s).mem = s.mem := by
  have order : linearSpans 458 (sites7.take 2) 466 := by decide +kernel
  have code : (sites7.take 2).filterMap projectedInstruction = recordLimitOps := by decide +kernel
  have members : ∀ site ∈ sites7.take 2, site ∈ sites linked := by
    intro site h
    have mem := List.mem_of_mem_take h
    unfold sites
    simp only [List.mem_append]
    tauto
  have grants : ∀ action ∈ Discv5.Reseed.RISCV64.dataTrace
      ((sites7.take 2).filterMap projectedInstruction) s, action.permitted s.mem = true := by
    rw [code]
    exact fun _ h => False.elim (List.not_mem_nil h)
  have path := (LinearMemory.of_trace order loaded exec grants).replay order members
    (image_fits linked) (image_aligned linked) pc
  rw [code] at path
  have tail := local_step (linked := linked) (offset := 466) (site := sites7[2])
    (op := .branch .ltu 17 5 74) (by cases linked <;> rfl) rfl (by decide +kernel) path.2 loaded exec
    (fun _ h => False.elim (List.not_mem_nil h))
  refine ⟨path.1.append tail, ?_⟩
  let before := run recordLimitOps s
  have count : before.reg 5#5 = s.reg 24#5 - 131#64 := by
    simp (config := {decide := true}) [before, recordLimitOps, run, Instruction.step, reg_put,
      reg_advance, BitVec.sub_eq_add_neg]
  have bound : before.reg 17#5 = 300#64 := by
    simp (config := {decide := true}) [before, recordLimitOps, run, Instruction.step, reg_put]
  have condition : (before.reg 17).toNat < (before.reg 5).toNat ↔
      300 < (s.reg 24#5 - 131#64).toNat := by
    change (before.reg 17#5).toNat < (before.reg 5#5).toNat ↔ _
    rw [bound, count]
    rfl
  change (recordLimitBranch.step before).pc = _ ∧ (recordLimitBranch.step before).reg 5 = _ ∧
    (recordLimitBranch.step before).mem = _
  simp only [recordLimitBranch, Instruction.step, Branch.taken, BitVec.ult_eq_decide, decide_eq_true_eq, condition]
  by_cases large : 300 < (s.reg 24#5 - 131#64).toNat
  · simp only [if_pos large]
    refine ⟨?_, count, rfl⟩
    change before.pc + 74#64 = _
    rw [path.2, BitVec.add_assoc]
    rfl
  · simp only [if_neg large]
    refine ⟨?_, count, rfl⟩
    change before.pc + 4#64 = _
    rw [path.2, BitVec.add_assoc]
    rfl

def recordCountStore (s : CPU) : CPU := (⟨.store .double 5 19 216, 4⟩ : Instruction).step s
theorem record_count_executed {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 470#64)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (exec : s.mem.canExec (linkedAddress linked) fetchExtent = true)
    (write : (Access.write (s.reg 19 + 216#64) .double).permitted s.mem = true) :
    LogicalLocalPath linked (linkedAddress linked) s [sites7[3]] (recordCountStore s) ∧
    (recordCountStore s).pc = linkedAddress linked + 474#64 ∧
    (recordCountStore s).mem = s.mem.write64 (s.reg 19 + 216#64) (s.reg 5) := by
  refine ⟨local_step (linked := linked) (offset := 470) (site := sites7[3])
    (by cases linked <;> rfl) rfl (by decide +kernel) pc loaded exec ?_, ?_, rfl⟩
  · intro action h
    simp [Op.accesses] at h
    exact h.symm ▸ write
  · change s.pc + 4#64 = _
    rw [pc, BitVec.add_assoc]
    rfl

end Discv5.PacketDecode.RISCV64
