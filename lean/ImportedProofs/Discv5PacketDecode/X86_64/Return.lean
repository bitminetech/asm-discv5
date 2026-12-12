import ImportedProofs.Discv5PacketDecode.X86_64.Setup

namespace Discv5.PacketDecode.X86_64

open X86

def release : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 1064), 7⟩
def restoreReg (reg : GPR) (len : Nat) : Instr := ⟨.pop .q (.reg reg), len⟩
def restore : List Instr :=
  [release, restoreReg .r15 2, restoreReg .r14 2, restoreReg .r13 2, restoreReg .r12 2,
   restoreReg .rbp 1, restoreReg .rbx 1]
def returnInst : Instr := ⟨.ret, 1⟩

set_option maxRecDepth 8192 in
theorem epilogue_decodes :
    (offsets.drop 148).map (decode archiveTemplate) = (restore ++ [returnInst]).map some := by
  decide +kernel

attribute [local irreducible] Mem.readSize Mem.writeSize

private theorem step_release (s : Cpu) (live : s.ms = none) :
    step release s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp + 1064#64)
      rip := s.rip + 7#64
      flags := Flags.add .q (s.regs.get .rsp) 1064#64 s.flags} := by
  simp [release, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Flags.addResult]

private theorem step_restore (s : Cpu) (live : s.ms = none) (r : GPR) (len : Nat) (notSp : GPR.rsp ≠ r) :
    step (restoreReg r len) s = {s with
      regs := (s.regs.set .rsp (s.regs.get .rsp + 8#64)).set r (s.mem.readSize .q (s.regs.get .rsp))
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [restoreReg, step_pop_reg _ _ live notSp, Size.bytes, Value.writeView]

private theorem step_return (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    step returnInst s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp + 8#64)
      rip := s.mem.readSize .q (s.regs.get .rsp)} := by
  rw [returnInst, step_ret_taken live target]
  rfl

structure Spills (original : Cpu) (current : Mem) : Prop where
  rbx : current.readSize .q (original.regs.get .rsp - 8#64) = original.regs.get .rbx
  rbp : current.readSize .q (original.regs.get .rsp - 16#64) = original.regs.get .rbp
  r12 : current.readSize .q (original.regs.get .rsp - 24#64) = original.regs.get .r12
  r13 : current.readSize .q (original.regs.get .rsp - 32#64) = original.regs.get .r13
  r14 : current.readSize .q (original.regs.get .rsp - 40#64) = original.regs.get .r14
  r15 : current.readSize .q (original.regs.get .rsp - 48#64) = original.regs.get .r15
  returnAddress : current.readSize .q (original.regs.get .rsp) = original.mem.readSize .q (original.regs.get .rsp)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem restore_state (s : Cpu) (live : s.ms = none) :
    let out := runLinear restore s
    let sp := s.regs.get .rsp + 1064#64
    out.rip = s.rip + 17#64 ∧ out.ms = none ∧ out.mem = s.mem ∧
    out.regs.get .rsp = s.regs.get .rsp + 1112#64 ∧ out.regs.get .rax = s.regs.get .rax ∧
    out.regs.get .r15 = s.mem.readSize .q sp ∧
    out.regs.get .r14 = s.mem.readSize .q (sp + 8#64) ∧
    out.regs.get .r13 = s.mem.readSize .q (sp + 16#64) ∧
    out.regs.get .r12 = s.mem.readSize .q (sp + 24#64) ∧
    out.regs.get .rbp = s.mem.readSize .q (sp + 32#64) ∧
    out.regs.get .rbx = s.mem.readSize .q (sp + 40#64) := by
  have not15 : GPR.rsp ≠ .r15 := by decide
  have not14 : GPR.rsp ≠ .r14 := by decide
  have not13 : GPR.rsp ≠ .r13 := by decide
  have not12 : GPR.rsp ≠ .r12 := by decide
  have notBP : GPR.rsp ≠ .rbp := by decide
  have notBX : GPR.rsp ≠ .rbx := by decide
  simp [runLinear, restore, step_release, step_restore, not15, not14, not13, not12, notBP, notBX,
    live, Regs.get_set_ne, BitVec.add_assoc]

set_option maxRecDepth 12000 in
/-- Release the native 1,064-byte local frame and restore the six nonvolatiles. -/
theorem returned {entry s : Cpu} (live : s.ms = none) (stack : s.regs.get .rsp = privateStack entry)
    (spills : Spills entry s.mem)
    (target : canonical (entry.mem.readSize .q (entry.regs.get .rsp)) = true) :
    let out := step returnInst (runLinear restore s)
    out.rip = entry.mem.readSize .q (entry.regs.get .rsp) ∧
    out.ms = none ∧ out.mem = s.mem ∧ out.regs.get .rsp = entry.regs.get .rsp + 8#64 ∧
    out.regs.get .rax = s.regs.get .rax ∧
    out.regs.get .rbx = entry.regs.get .rbx ∧ out.regs.get .rbp = entry.regs.get .rbp ∧
    out.regs.get .r12 = entry.regs.get .r12 ∧ out.regs.get .r13 = entry.regs.get .r13 ∧
    out.regs.get .r14 = entry.regs.get .r14 ∧ out.regs.get .r15 = entry.regs.get .r15 := by
  let restored := runLinear restore s
  obtain ⟨_, alive, memory, sp, status, r15, r14, r13, r12, rbp, rbx⟩ := restore_state s live
  have restoredSP : restored.regs.get .rsp = entry.regs.get .rsp := by
    change restored.regs.get .rsp = _ at sp
    rw [sp, stack, privateStack, BitVec.sub_add_cancel]
  have link : restored.mem.readSize .q (restored.regs.get .rsp) =
      entry.mem.readSize .q (entry.regs.get .rsp) := by
    rw [restoredSP]
    exact memory ▸ spills.returnAddress
  have valid : canonical (restored.mem.readSize .q (restored.regs.get .rsp)) = true := link ▸ target
  change (step returnInst restored).rip = _ ∧ _
  rw [step_return restored alive valid]
  refine ⟨link, alive, memory, ?_, status, rbx.trans ?_, rbp.trans ?_, r12.trans ?_,
    r13.trans ?_, r14.trans ?_, r15.trans ?_⟩
  · change restored.regs.get .rsp + 8#64 = _
    rw [restoredSP]
  · simpa only [stack, privateStack, BitVec.sub_eq_add_neg, BitVec.add_assoc] using spills.rbx
  · simpa only [stack, privateStack, BitVec.sub_eq_add_neg, BitVec.add_assoc] using spills.rbp
  · simpa only [stack, privateStack, BitVec.sub_eq_add_neg, BitVec.add_assoc] using spills.r12
  · simpa only [stack, privateStack, BitVec.sub_eq_add_neg, BitVec.add_assoc] using spills.r13
  · simpa only [stack, privateStack, BitVec.sub_eq_add_neg, BitVec.add_assoc] using spills.r14
  · simpa only [stack, privateStack, BitVec.sub_eq_add_neg, BitVec.add_assoc] using spills.r15

end Discv5.PacketDecode.X86_64
