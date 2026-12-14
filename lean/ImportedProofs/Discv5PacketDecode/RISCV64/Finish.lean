import ImportedProofs.Discv5PacketDecode.RISCV64.SizeGuard

namespace Discv5.PacketDecode.RISCV64

open Crypto.RISCV64
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def successSite : Site := sites8[0]'(by decide)
def successJumpSite : Site := sites8[1]'(by decide)
def invalidSite : Site := sites8[2]'(by decide)
def restoreSites : List Site := (sites8.drop 3).take 14
def returnSite : Site := sites8[17]'(by decide)

def successStatus (s : CPU) : CPU :=
  (⟨.jump 4, 2⟩ : Instruction).step ((⟨.addi 10 0 0, 2⟩ : Instruction).step s)

def invalidStatus (s : CPU) : CPU := (⟨.addi 10 0 6, 2⟩ : Instruction).step s

def restoreFrame (s : CPU) : CPU := run (restoreSites.filterMap projectedInstruction) s

theorem invalid_executed {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 540#64)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (x : s.mem.canExec (linkedAddress linked) fetchExtent = true) :
    LogicalLocalPath linked (linkedAddress linked) s [invalidSite] (invalidStatus s) ∧
    (invalidStatus s).pc = linkedAddress linked + 542#64 ∧
    (invalidStatus s).reg 10 = 6#64 ∧ (invalidStatus s).mem = s.mem := by
  have present : siteAt linked 540 = some invalidSite := by cases linked <;> rfl
  refine ⟨local_step (op := .addi 10 0 6) present rfl (by decide +kernel) pc loaded x
     (fun _ h => False.elim (List.not_mem_nil h)), ?_, ?_, rfl⟩
  · simp [invalidStatus, Instruction.step, pc, BitVec.add_assoc]
  · change ((s.advance 2).put 10 (s.reg 0 + 6)).reg 10 = _
    simp (config := {decide := true}) [reg_put]
    rfl

theorem success_executed {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 536#64)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (x : s.mem.canExec (linkedAddress linked) fetchExtent = true) :
    LogicalLocalPath linked (linkedAddress linked) s [successSite, successJumpSite] (successStatus s) ∧
    (successStatus s).pc = linkedAddress linked + 542#64 ∧
    (successStatus s).reg 10 = 0#64 ∧ (successStatus s).mem = s.mem := by
  let set := (⟨.addi 10 0 0, 2⟩ : Instruction).step s
  have writeSite : siteAt linked 536 = some successSite := by cases linked <;> rfl
  have jumpSite : siteAt linked 538 = some successJumpSite := by cases linked <;> rfl
  have atJump : set.pc = linkedAddress linked + 538#64 := by
    simp [set, Instruction.step, pc, BitVec.add_assoc]
  have stored : set.mem = s.mem := rfl
  have write : LogicalLocalPath linked (linkedAddress linked) s [successSite] set :=
    local_step (op := .addi 10 0 0) writeSite rfl (by decide +kernel) pc loaded x
      (fun _ h => False.elim (List.not_mem_nil h))
  have jump : LogicalLocalPath linked (linkedAddress linked) set [successJumpSite] (successStatus s) :=
    local_step (op := .jump 4) jumpSite rfl (by decide +kernel) atJump (stored.symm ▸ loaded)
      (stored.symm ▸ x) (fun _ h => False.elim (List.not_mem_nil h))
  refine ⟨write.append jump, ?_, ?_, rfl⟩
  · simp [successStatus, Instruction.step, pc, BitVec.add_assoc]
  · change ((s.advance 2).put 10 (s.reg 0 + 0)).reg 10 = _
    simp (config := {decide := true}) [reg_put]
    rfl

theorem restore_executed {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 542#64)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (x : s.mem.canExec (linkedAddress linked) fetchExtent = true)
    (reads : ∀ a ∈ Discv5.Reseed.RISCV64.dataTrace (restoreSites.filterMap projectedInstruction) s,
      a.permitted s.mem = true) :
    LogicalLocalPath linked (linkedAddress linked) s restoreSites (restoreFrame s) ∧
    (restoreFrame s).pc = linkedAddress linked + 572#64 := by
  have ordered : linearSpans 542 restoreSites 572 := by decide +kernel
  have block : ∀ site ∈ restoreSites, site ∈ sites linked := by
    intro site member
    have tail : site ∈ sites8 := List.mem_of_mem_drop (List.mem_of_mem_take member)
    unfold sites
    simp only [List.mem_append]
    exact .inr tail
  exact (LinearMemory.of_trace ordered loaded x reads).replay ordered block (image_fits linked)
    (image_aligned linked) pc

theorem return_executed {linked : LinkedImage} {s : CPU}
    (pc : s.pc = linkedAddress linked + 572#64)
    (loaded : WrapperLoaded linked (linkedAddress linked) s.mem)
    (x : s.mem.canExec (linkedAddress linked) fetchExtent = true) :
    LogicalLocalPath linked (linkedAddress linked) s [returnSite] ((⟨.ret, 2⟩ : Instruction).step s) := by
  have jumpSite : siteAt linked 572 = some returnSite := by cases linked <;> rfl
  exact local_step (op := .ret) jumpSite rfl (by decide +kernel) pc loaded x
    (fun _ h => False.elim (List.not_mem_nil h))

def restoreInstructions : List Instruction :=
  [⟨.load .double 1 2 0, 2⟩,
   ⟨.load .double 8 2 8, 2⟩,
   ⟨.load .double 9 2 16, 2⟩,
   ⟨.load .double 18 2 24, 2⟩,
   ⟨.load .double 19 2 32, 2⟩,
   ⟨.load .double 20 2 40, 2⟩,
   ⟨.load .double 21 2 48, 2⟩,
   ⟨.load .double 22 2 56, 2⟩,
   ⟨.load .double 23 2 64, 2⟩,
   ⟨.load .double 24 2 72, 2⟩,
   ⟨.load .double 25 2 80, 2⟩,
   ⟨.load .double 26 2 88, 2⟩,
   ⟨.load .double 27 2 96, 2⟩,
   ⟨.addi 2 2 1152, 4⟩]

theorem restore_instructions : restoreSites.filterMap projectedInstruction = restoreInstructions := by
  decide +kernel

theorem restore_shape (s initial : CPU)
    (frame : s.reg 2 = frameBase initial)
    (cells : ∀ i, i < 13 → s.mem.read64 (frameBase initial + BitVec.ofNat 64 (8 * i)) =
      savedWord initial i) :
    (restoreFrame s).reg 2 = initial.reg 2 ∧
    (restoreFrame s).reg 10 = s.reg 10 ∧
    (∀ r ∈ saveRegisters, (restoreFrame s).reg r = initial.reg r) ∧
    (restoreFrame s).mem = s.mem := by
  have words : s.mem.read64 (frameBase initial + 0#64) = initial.reg 1 ∧
    s.mem.read64 (frameBase initial + 8#64) = initial.reg 8 ∧
    s.mem.read64 (frameBase initial + 16#64) = initial.reg 9 ∧
    s.mem.read64 (frameBase initial + 24#64) = initial.reg 18 ∧
    s.mem.read64 (frameBase initial + 32#64) = initial.reg 19 ∧
    s.mem.read64 (frameBase initial + 40#64) = initial.reg 20 ∧
    s.mem.read64 (frameBase initial + 48#64) = initial.reg 21 ∧
    s.mem.read64 (frameBase initial + 56#64) = initial.reg 22 ∧
    s.mem.read64 (frameBase initial + 64#64) = initial.reg 23 ∧
    s.mem.read64 (frameBase initial + 72#64) = initial.reg 24 ∧
    s.mem.read64 (frameBase initial + 80#64) = initial.reg 25 ∧
    s.mem.read64 (frameBase initial + 88#64) = initial.reg 26 ∧
    s.mem.read64 (frameBase initial + 96#64) = initial.reg 27 :=
    ⟨cells 0 (by decide), cells 1 (by decide), cells 2 (by decide), cells 3 (by decide), cells 4 (by decide), cells 5 (by decide), cells 6 (by decide), cells 7 (by decide), cells 8 (by decide), cells 9 (by decide), cells 10 (by decide), cells 11 (by decide), cells 12 (by decide)⟩
  obtain ⟨at1, at8, at9, at18, at19, at20, at21, at22, at23, at24, at25, at26, at27⟩ := words
  simp only [restoreFrame, restore_instructions, restoreInstructions, run, List.foldl_cons,
    List.foldl_nil, Instruction.step, Width.load, reg_put, reg_advance, memory_put, memory_advance, frame]
  simp only [if_true, saveRegisters, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · simp [frameBase, BitVec.sub_add_cancel]
  constructor
  · trivial
  constructor
  · intro r present
    rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact at1
    · exact at8
    · exact at9
    · exact at18
    · exact at19
    · exact at20
    · exact at21
    · exact at22
    · exact at23
    · exact at24
    · exact at25
    · exact at26
    · exact at27
  · trivial

end Discv5.PacketDecode.RISCV64
