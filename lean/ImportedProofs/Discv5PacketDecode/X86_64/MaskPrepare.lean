import ImportedProofs.Discv5PacketDecode.X86_64.MaskCount

namespace Discv5.PacketDecode.X86_64

open X86

def putWord (base : GPR) (disp : Val) (src : Operand) (len : Nat) : Instr :=
  ⟨.mov .q (.mem (adr base disp)) src, len⟩

def pointer (dst base : GPR) (disp : Val) (len : Nat) : Instr :=
  ⟨.lea .q dst (adr base disp), len⟩

def add (dst src : GPR) : Instr := ⟨.bin .add .q (.reg dst) (.reg src), 3⟩

def setIV : List Instr :=
  [loadWord .r13 .rbx 8 4, add .r13 .rbx, loadWord .rax .r13 0 4,
   putWord .r12 0 (.reg .rax) 4, loadWord .rax .r13 8 4, putWord .r12 8 (.reg .rax) 5]

def setMaskLists : List Instr :=
  [putWord .rsp 16 (.reg .rcx) 5, putWord .rsp 0 (.imm 520) 8,
   putWord .rsp 8 (.imm 24) 9, putWord .rsp 536 (.imm 0) 12,
   putWord .rsp 520 (.imm 520) 12, putWord .rsp 528 (.imm 24) 12,
   pointer .rdi .rsp 24 5, pointer .rsi .r13 16 4, move .rdx .rcx]

def setCtrArguments : List Instr :=
  [move .rdi .rbp, pointer .rsi .r12 0 4, pointer .rdx .rsp 0 4, pointer .rcx .rsp 520 8]

set_option maxRecDepth 8192 in
theorem preparation_decodes :
    [53, 57, 60, 64, 68, 72].map (decode archiveTemplate) = setIV.map some ∧
    [93, 98, 106, 115, 127, 139, 151, 156, 160].map (decode archiveTemplate) = setMaskLists.map some ∧
    [168, 171, 175, 179].map (decode archiveTemplate) = setCtrArguments.map some := by
  decide +kernel

attribute [local irreducible] Mem.readSize Mem.writeSize

theorem step_putRegister (s : Cpu) (live : s.ms = none) (base src : GPR) (disp : Val) (len : Nat) :
    step (putWord base disp (.reg src) len) s = {s with
      mem := s.mem.writeSize .q (s.regs.get base + disp) (s.regs.get src)
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [putWord, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, adr, Ea.addr, Ea.offset]

theorem step_putImmediate (s : Cpu) (live : s.ms = none) (base : GPR) (disp val : Val) (len : Nat) :
    step (putWord base disp (.imm val) len) s = {s with
      mem := s.mem.writeSize .q (s.regs.get base + disp) val
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [putWord, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, adr, Ea.addr, Ea.offset]

theorem step_pointer (s : Cpu) (live : s.ms = none) (dst base : GPR) (disp : Val) (len : Nat) :
    step (pointer dst base disp len) s = {s with
      regs := s.regs.set dst (s.regs.get base + disp)
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [pointer, step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, adr, Ea.offset, Value.writeView]

theorem step_addWord (s : Cpu) (live : s.ms = none) (dst src : GPR) :
    step (add dst src) s = {s with
      regs := s.regs.set dst (s.regs.get dst + s.regs.get src)
      rip := s.rip + 3#64
      flags := Flags.add .q (s.regs.get dst) (s.regs.get src) s.flags} := by
  simp [add, step_add_reg_reg _ _ _ live, Cpu.getReg, Value.writeView, Flags.addResult]

def packetAddress (s : Cpu) : Val :=
  s.mem.readSize .q (s.regs.get .rbx + 8#64) + s.regs.get .rbx

def writtenIV (s : Cpu) : Mem :=
  let p := packetAddress s
  let dst := s.regs.get .r12
  let first := s.mem.writeSize .q dst (s.mem.readSize .q p)
  first.writeSize .q (dst + 8#64) (first.readSize .q (p + 8#64))

set_option maxRecDepth 10000 in
theorem iv_state (s : Cpu) (live : s.ms = none) :
    let out := runLinear setIV s
    out.rip = s.rip + 24#64 ∧ out.ms = none ∧ out.flags.df = s.flags.df ∧
    out.regs.get .r13 = packetAddress s ∧ out.mem = writtenIV s ∧
    out.regs.get .rbp = s.regs.get .rbp ∧ out.regs.get .r12 = s.regs.get .r12 ∧
    out.regs.get .r14 = s.regs.get .r14 ∧ out.regs.get .rsp = s.regs.get .rsp := by
  simp [runLinear, setIV, step_loadWord, step_addWord, step_putRegister, live, packetAddress, writtenIV,
    Flags.add, Flags.addResult, Flags.fromResult, BitVec.add_assoc, Regs.get_set_ne]

def maskDescriptors (s : Cpu) : Mem :=
  let sp := s.regs.get .rsp
  let m := s.mem.writeSize .q (sp + 16#64) (s.regs.get .rcx)
  let m := m.writeSize .q sp 520
  let m := m.writeSize .q (sp + 8#64) 24
  let m := m.writeSize .q (sp + 536#64) 0
  let m := m.writeSize .q (sp + 520#64) 520
  m.writeSize .q (sp + 528#64) 24

set_option maxRecDepth 10000 in
theorem mask_copy_state (s : Cpu) (live : s.ms = none) :
    let out := runLinear setMaskLists s
    out.rip = s.rip + 70#64 ∧ out.ms = none ∧ out.flags = s.flags ∧ out.mem = maskDescriptors s ∧
    out.regs.get .rdi = s.regs.get .rsp + 24#64 ∧
    out.regs.get .rsi = s.regs.get .r13 + 16#64 ∧
    out.regs.get .rdx = s.regs.get .rcx ∧
    out.regs.get .r12 = s.regs.get .r12 ∧ out.regs.get .rbp = s.regs.get .rbp ∧
    out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .r14 = s.regs.get .r14 := by
  simp [runLinear, setMaskLists, step_putRegister, step_putImmediate, step_pointer, step_move, live,
    maskDescriptors, BitVec.add_assoc, Regs.get_set_ne]

set_option maxRecDepth 10000 in
theorem ctr_args_state (s : Cpu) (live : s.ms = none) :
    let out := runLinear setCtrArguments s
    out.rip = s.rip + 19#64 ∧ out.ms = none ∧ out.flags = s.flags ∧ out.mem = s.mem ∧
    out.regs.get .rdi = s.regs.get .rbp ∧
    out.regs.get .rsi = s.regs.get .r12 ∧
    out.regs.get .rdx = s.regs.get .rsp ∧
    out.regs.get .rcx = s.regs.get .rsp + 520#64 ∧
    out.regs.get .rsp = s.regs.get .rsp ∧
    out.regs.get .r12 = s.regs.get .r12 ∧ out.regs.r14 = s.regs.r14 := by
  simp [runLinear, setCtrArguments, step_move, step_pointer, live, BitVec.add_assoc, Regs.get_set_ne]
  rfl

end Discv5.PacketDecode.X86_64
