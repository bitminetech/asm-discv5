import Requirements.Discv5ShellReceiveX86_64WindowsEntry
import Proofs.Discv5ShellReceiveWindowsWords
import Proofs.Discv5BucketX86_64Memory

namespace Discv5.ShellReceive.X86_64.Windows

open X86

set_option linter.unusedSimpArgs false

private def field (offset : Val) : Ea := {base := some .r12, disp := offset}
private def size : Instr := ⟨.mov .q (.mem (field 0)) (.imm 24), 8⟩
private def kind : Instr := ⟨.mov .q (.mem (field 8)) (.imm 8), 9⟩
private def diagnostic : Instr := ⟨.mov .q (.mem (field 16)) (.reg .r13), 5⟩
private def status : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

theorem idleDecode :
    ((chunks.drop 70).take 4).map decode = [size, kind, diagnostic, status].map some := by
  decide +kernel

def idleMemory (m : Mem) (pointer value : Val) : Mem :=
  ((m.writeSize .q pointer 24).writeSize .q (pointer + 8) 8).writeSize .q (pointer + 16) value

def publishIdle (s : Cpu) : Cpu :=
  step status (step diagnostic (step kind (step size s)))

private theorem writeSize (s : Cpu) (live : s.ms = none) :
    step size s = { s with mem := s.mem.writeSize .q s.regs.r12 24, rip := s.rip + 8 } := by
  simp [size, field, step, wellFormed2, Operand.isMem, Cpu.stopped, live, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask]

private theorem writeKind (s : Cpu) (live : s.ms = none) :
    step kind s = { s with mem := s.mem.writeSize .q (s.regs.r12 + 8) 8, rip := s.rip + 9 } := by
  simp [kind, field, step, wellFormed2, Operand.isMem, Cpu.stopped, live, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Regs.get, Value.trunc, Size.mask]

private theorem writeDiagnostic (s : Cpu) (live : s.ms = none) :
    step diagnostic s =
      { s with mem := s.mem.writeSize .q (s.regs.r12 + 16) s.regs.r13, rip := s.rip + 5 } := by
  rw [diagnostic, step_mov_mem_reg .q (field 16) .r13 live rfl]
  simp [field, Ea.addr, Ea.offset, Cpu.getReg, Regs.get, Value.trunc_q]

private theorem writeStatus (s : Cpu) (live : s.ms = none) :
    (step status s).regs.rax = 0 ∧ (step status s).mem = s.mem ∧
      (step status s).rip = s.rip + 2 ∧ (step status s).regs.rsp = s.regs.rsp := by
  rw [status, step_xor_reg_reg .d .rax .rax live]
  simp [Regs.set, Value.writeView, Value.trunc, Size.mask]

theorem publish_idle (s : Cpu) (live : s.ms = none) :
    let out := publishIdle s
    out.mem = idleMemory s.mem s.regs.r12 s.regs.r13 ∧
      out.regs.rax = 0 ∧ out.rip = s.rip + 24 ∧ out.regs.rsp = s.regs.rsp := by
  let t := step diagnostic (step kind (step size s))
  have executed : t = { s with mem := idleMemory s.mem s.regs.r12 s.regs.r13, rip := s.rip + 22 } := by
    simp [t, writeSize, writeKind, writeDiagnostic, live, idleMemory, BitVec.add_assoc]
  have running : t.ms = none := by rw [executed]; exact live
  obtain ⟨rax, mem, rip, rsp⟩ := writeStatus t running
  change (step status t).mem = _ ∧ (step status t).regs.rax = _ ∧
    (step status t).rip = _ ∧ (step status t).regs.rsp = _
  rw [mem, rax, rip, rsp, executed]
  simp [BitVec.add_assoc]

private theorem readOtherWord (m : Mem) (pointer value : Val)
    (reader writer : Nat) (readFits : reader + 8 ≤ 24) (writeFits : writer + 8 ≤ 24)
    (apart : reader + 8 ≤ writer ∨ writer + 8 ≤ reader) :
    (m.writeSize .q (pointer + BitVec.ofNat 64 writer) value).readSize .q
      (pointer + BitVec.ofNat 64 reader) = m.readSize .q (pointer + BitVec.ofNat 64 reader) := by
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro i hi
  apply Discv5.Bucket.X86_64.writeN_outside
  intro j hj
  exact Discv5.ShellReceive.WindowsWait.headerWordsApart pointer reader writer i j
    readFits writeFits apart hi hj

theorem idle_memory_words (m : Mem) (pointer value : Val) :
    let written := idleMemory m pointer value
    written.readSize .q pointer = 24 ∧ written.readSize .q (pointer + 8) = 8 ∧
      written.readSize .q (pointer + 16) = value := by
  let sized := m.writeSize .q pointer 24
  let tagged := sized.writeSize .q (pointer + 8) 8
  have afterDiagSize := readOtherWord tagged pointer value 0 16 (by decide) (by decide) (by decide)
  have afterKindSize := readOtherWord sized pointer 8 0 8 (by decide) (by decide) (by decide)
  have afterDiagKind := readOtherWord tagged pointer value 8 16 (by decide) (by decide) (by decide)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at afterDiagSize afterKindSize afterDiagKind
  exact ⟨afterDiagSize.trans (afterKindSize.trans (Discv5.Bucket.X86_64.read_write_word _ _ _)),
    afterDiagKind.trans (Discv5.Bucket.X86_64.read_write_word _ _ _), Discv5.Bucket.X86_64.read_write_word _ _ _⟩

end Discv5.ShellReceive.X86_64.Windows
