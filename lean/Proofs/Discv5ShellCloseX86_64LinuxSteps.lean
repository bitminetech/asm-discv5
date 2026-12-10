import Proofs.Discv5ShellCloseX86_64LinuxReplay
import Proofs.Discv5BucketX86_64Execute

namespace Discv5.ShellClose.X86_64.Linux

open X86 Discv5.Baseline Discv5.ShellClose.Linux

set_option linter.unusedSimpArgs false

private theorem full_mask (x : Val) : x &&& Size.mask .q = x := BitVec.and_allOnes
private theorem full_bits (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes

def loadedSocket (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := found s}, rip := s.rip + 3}

def testedSocket (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax closed s.flags, rip := s.rip + 4}

def selectedPath (s : Cpu) : Cpu :=
  {s with rip := if s.flags.zf then s.rip + 2 + 17 else s.rip + 2}

def clearedSocket (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rdi closed, rip := s.rip + 7}

def movedSocket (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rax}, rip := s.rip + 3}

def setNumber (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 3}, rip := s.rip + 5}

def zeroStatus (s : Cpu) : Cpu :=
  let (af, next) := s.undefBit
  ((next.setFlags (Flags.logic .d 0 af next.flags)).setReg .d .rax 0).setRip (s.rip + 2)

def returned (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := continuation s}

theorem load_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi}), 3⟩ s = loadedSocket s := by
  rw [step_mov_reg_mem .q .rax _ live rfl]
  simp [loadedSocket, found, Value.writeView, Value.trunc, Size.mask, Ea.addr, Ea.offset, Regs.get, Regs.set,
    full_mask, full_bits]

theorem test_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩ s = testedSocket s := by
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setFlags,
    Cpu.getReg, Cpu.readOperand, Regs.get, Value.trunc, Size.mask, full_mask, full_bits, testedSocket, closed]

theorem select_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 2 + 17) = true) :
    step ⟨.jcc .e 17, 2⟩ s = selectedPath s := by
  rw [step_jcc .e 17 live (fun _ => target)]
  rfl

theorem clear_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.mem {base := some .rdi}) (.imm (-1)), 7⟩ s = clearedSocket s := by
  simp [step, Cpu.stopped, live, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, wellFormed2, Operand.isMem, Cpu.writeMem,
    Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask, clearedSocket, closed]

theorem move_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩ s = movedSocket s := by
  rw [step_mov_reg_reg .q .rdi .rax live]
  simp [movedSocket, Cpu.getReg, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, full_mask, full_bits]

theorem number_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.mov .d (.reg .rax) (.imm 3), 5⟩ s = setNumber s := by
  rw [step_mov_reg_imm .d .rax 3 live]
  rfl

theorem zero_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s = zeroStatus s := by
  change (if s.stopped then s else
    let res := Value.trunc .d (s.getReg .d .rax ^^^ s.getReg .d .rax)
    let (af, next) := s.undefBit
    ((next.setFlags (Flags.logic .d res af next.flags)).setReg .d .rax res).setRip (s.rip + 2#64)) = _
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false,
    BitVec.xor_self, Value.trunc, BitVec.zero_and, zeroStatus]
  rfl

theorem return_effect (s : Cpu) (live : s.ms = none) (target : canonical (continuation s) = true) :
    step ⟨.ret, 1⟩ s = returned s := by
  rw [Discv5.Bucket.X86_64.return_effect s live target]
  simp [returned, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask,
    Discv5.Bucket.X86_64.continuation, continuation, full_mask, full_bits]

theorem compare_socket (s : Cpu) :
    (testedSocket (loadedSocket s)).flags.zf = (found s == closed) := by
  simp only [testedSocket, loadedSocket, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero,
    Value.trunc, Size.mask, full_mask, full_bits]
  apply Bool.eq_iff_iff.mpr
  simp [beq_iff_eq, BitVec.sub_eq_iff_eq_add, full_bits]

end Discv5.ShellClose.X86_64.Linux
