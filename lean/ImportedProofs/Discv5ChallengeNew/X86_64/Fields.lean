import ImportedProofs.Discv5ChallengeNew.X86_64.Setup

namespace Discv5.ChallengeNew.X86_64

open X86

def secondCopy : List Instr := [pointer .rdi .rbx 32 4, pointer .rsi .r15 32 4, literal .rdx 32]

def protocolSource : Instr := ⟨.lea .q .rsi {ripRel := true, disp := -0x1539#64}, 7⟩

def protocolCopy : List Instr := [pointer .rdi .rbx 88 4, protocolSource, literal .rdx 6]

def saveByte (offset value : Val) (length : Nat) : Instr :=
  ⟨.mov .b (.mem {base := some .rax, disp := offset}) (.imm value), length⟩

def nonceCopy : List Instr :=
  [saveByte 0 0 3, saveByte 1 1 4, saveByte 2 1 4, pointer .rdi .rax 3 4,
   pointer .rsi .r13 16 4, literal .rdx 12]

def secondDraw : List Instr :=
  [saveByte 0 0 3, saveByte 1 24 4, pointer .rbp .rax 2 4, move .rdi .r12, move .rsi .rbp,
   literal .rdx 16]

def findNode : List Instr := [move .rdi .r15, pointer .rsi .r13 40 4]

def writeSequence : List Instr := [move .rsi .rax, pointer .rdi .rbp 16 4, literal .rdx 8]

theorem field_instructions :
    [([48, 52, 56], secondCopy), ([94, 98, 105], protocolCopy),
     ([115, 118, 122, 126, 130, 134], nonceCopy), ([144, 147, 151, 155, 158, 161], secondDraw),
     ([171, 174], findNode), ([192, 195, 199], writeSequence)].all
      (fun (indices, instructions) => indices.map fetchAt == instructions.map some) = true := by decide +kernel

attribute [local irreducible] Mem.writeSize

theorem step_protocolSource (s : Cpu) (live : s.ms = none) :
    step protocolSource s = {s with
      regs := s.regs.set .rsi (s.rip + 7#64 - 0x1539#64), rip := s.rip + 7#64} := by
  simp [protocolSource, step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, Ea.offset, Value.writeView, BitVec.sub_eq_add_neg]

theorem step_saveByte (s : Cpu) (live : s.ms = none) (offset value : Val) (length : Nat) :
    step (saveByte offset value length) s = {s with
      mem := s.mem.writeSize .b (s.regs.get .rax + offset) (Value.trunc .b value)
      rip := s.rip + BitVec.ofNat 64 length} := by
  simp [saveByte, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset]

theorem prepare_protocol (s : Cpu) (live : s.ms = none) :
    let t := executeLinear protocolCopy s
    t.rip = s.rip + 16#64 ∧ t.ms = none ∧ t.mem = s.mem ∧
    t.regs.get .rsi = s.rip + 11#64 - 0x1539#64 ∧ t.regs.get .rdi = s.regs.get .rbx + 88#64 ∧
    t.regs.get .rdx = 6#64 := by
  simp [executeLinear, protocolCopy, step_pointer, step_protocolSource, step_literal, live,
    BitVec.add_assoc, Regs.get_set_ne, Value.trunc, Size.mask]

theorem prepare_nonce (s : Cpu) (live : s.ms = none) :
    let t := executeLinear nonceCopy s
    let a := s.regs.get .rax
    t.rip = s.rip + 24#64 ∧ t.ms = none ∧
    t.mem = ((s.mem.writeSize .b a 0#64).writeSize .b (a + 1#64) 1#64).writeSize .b (a + 2#64) 1#64 ∧
    t.regs.get .rdi = a + 3#64 ∧ t.regs.get .rsi = s.regs.get .r13 + 16#64 ∧
    t.regs.get .rdx = 12#64 := by
  simp [executeLinear, nonceCopy, step_saveByte, step_pointer, step_literal, live,
    BitVec.add_assoc, Regs.get_set_ne, Value.trunc, Size.mask]

theorem prepare_second_draw (s : Cpu) (live : s.ms = none) :
    let t := executeLinear secondDraw s
    let a := s.regs.get .rax
    t.rip = s.rip + 22#64 ∧ t.ms = none ∧
    t.mem = (s.mem.writeSize .b a 0#64).writeSize .b (a + 1#64) 24#64 ∧
    t.regs.get .rbp = a + 2#64 ∧ t.regs.get .rsi = a + 2#64 ∧
    t.regs.get .rdi = s.regs.get .r12 ∧ t.regs.get .rdx = 16#64 := by
  simp [executeLinear, secondDraw, step_saveByte, step_pointer, step_move, step_literal, live,
    BitVec.add_assoc, Regs.get_set_ne, Value.trunc, Size.mask]

end Discv5.ChallengeNew.X86_64
