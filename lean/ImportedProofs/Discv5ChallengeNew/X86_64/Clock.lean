import ImportedProofs.Discv5ChallengeNew.X86_64.Setup

namespace Discv5.ChallengeNew.X86_64

open X86

def increment : Instr := ⟨.un .inc .q (.reg .rax), 3⟩

def saveClock : Instr := ⟨.mov .q (.mem {base := some .rbx, disp := 64}) (.reg .rax), 4⟩

def prepareDraw : List Instr :=
  [loadWord .rax .r15 24, increment, saveClock, move .rdi .r12, pointer .rsi .rbx 72 4,
    literal .rdx 16]

theorem draw_decodes :
    [66, 70, 73, 77, 80, 84].map fetchAt = prepareDraw.map some := by decide +kernel

attribute [local irreducible] Mem.readSize Mem.writeSize

theorem step_saveClock (s : Cpu) (live : s.ms = none) :
    step saveClock s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rbx + 64#64) (s.regs.get .rax)
      rip := s.rip + 4#64} := by
  simp [saveClock, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset]

theorem step_increment (s : Cpu) (live : s.ms = none) :
    step increment s = {s with
      regs := s.regs.set .rax (s.regs.get .rax + 1#64)
      flags := Flags.inc .q (s.regs.get .rax) s.flags
      rip := s.rip + 3#64} := by
  simp [increment, step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Value.writeView, Flags.addResult, Cpu.setFlags]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2200000 in
set_option linter.unusedSimpArgs false in
theorem draw_arguments (s : Cpu) (live : s.ms = none) :
    let t := executeLinear prepareDraw s
    t.rip = s.rip + 23#64 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.regs.get .rbx = s.regs.get .rbx ∧
    t.regs.get .r12 = s.regs.get .r12 ∧ t.regs.get .r13 = s.regs.get .r13 ∧
    t.regs.get .r15 = s.regs.get .r15 ∧
    t.mem = s.mem.writeSize .q (s.regs.get .rbx + 64#64)
      (s.mem.readSize .q (s.regs.get .r15 + 24#64) + 1#64) ∧
    t.regs.get .rdi = s.regs.get .r12 ∧ t.regs.get .rsi = s.regs.get .rbx + 72#64 ∧
    t.regs.get .rdx = 16#64 := by
  simp [executeLinear, prepareDraw, step_loadWord, step_increment, step_saveClock,
    step_move, step_pointer, step_literal, live, Flags.inc, Flags.add, Flags.addResult, Flags.fromResult,
    BitVec.add_assoc, Regs.get_set_ne, Regs.get_set_same, Value.trunc, Size.mask]

end Discv5.ChallengeNew.X86_64
