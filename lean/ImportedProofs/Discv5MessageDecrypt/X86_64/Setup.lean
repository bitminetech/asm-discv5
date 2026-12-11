import ImportedProofs.Discv5MessageDecrypt.X86_64.Code
import X86.Theorems

namespace Discv5.MessageDecrypt.X86_64

open X86

def adr (reg : GPR) (disp : Val) : Ea := {base := some reg, disp := disp}

def save (reg : GPR) (len : Nat) : Instr := ⟨.push .q (.reg reg), len⟩

def reserve : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 1320), 7⟩

def move (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩

def loadWord (dst base : GPR) (disp : Val) (len : Nat) : Instr :=
  ⟨.mov .q (.reg dst) (.mem (adr base disp)), len⟩

def putWord (base : GPR) (disp : Val) (src : Operand) (len : Nat) : Instr :=
  ⟨.mov .q (.mem (adr base disp)) src, len⟩

def pointer (dst base : GPR) (disp : Val) (len : Nat) : Instr :=
  ⟨.lea .q dst (adr base disp), len⟩

def add (dst src : GPR) : Instr := ⟨.bin .add .q (.reg dst) (.reg src), 3⟩

def savedRegisters : List GPR := [.rbx, .rbp, .r12, .r13, .r14, .r15]

def prologue : List Instr :=
  [save .rbx 1, save .rbp 1, save .r12 2, save .r13 2, save .r14 2, save .r15 2,
   reserve, move .rbx .rdi, move .rbp .rsi, move .r12 .rdx, move .r13 .rcx,
   loadWord .r14 .rbx 544 7, loadWord .r15 .r12 16 5]

def prepareCopy : List Instr :=
  [putWord .rsp 16 (.reg .r15) 5, putWord .rsp 0 (.imm 1304) 8, putWord .rsp 8 (.imm 24) 9,
   loadWord .rsi .r12 8 5, add .rsi .r12, add .rsi .r14, pointer .rdi .rsp 24 5, move .rdx .r15]

def prepareOpen : List Instr :=
  [move .rdi .rbp, pointer .rsi .rbx 16 4, move .rdx .rsp, pointer .rcx .rbx 528 7, move .r8 .r13]

set_option cbv.warning false in
theorem decoded_prologue :
    (offsets.take 13).map (decode archive) = prologue.map some := by cbv

set_option cbv.warning false in
theorem decoded_prepare_copy :
    ((offsets.drop 19).take 8).map (decode archive) = prepareCopy.map some := by cbv

set_option cbv.warning false in
theorem decoded_prepare_open :
    ((offsets.drop 28).take 5).map (decode archive) = prepareOpen.map some := by cbv

def executeLinear (code : List Instr) (s : Cpu) : Cpu := code.foldl (fun c i => step i c) s

attribute [local irreducible] Mem.readSize Mem.writeSize

theorem step_save (s : Cpu) (live : s.ms = none) (r : GPR) (len : Nat) :
    step (save r len) s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.regs.get r)
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [save, step_push_reg _ _ live, Size.bytes, Cpu.getReg]

theorem step_reserve (s : Cpu) (live : s.ms = none) :
    step reserve s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp - 1320#64)
      rip := s.rip + 7#64
      flags := Flags.sub .q (s.regs.get .rsp) 1320#64 s.flags} := by
  simp [reserve, step_sub_reg_imm _ _ _ live, Cpu.getReg, Value.writeView, Flags.subResult]

theorem step_move (s : Cpu) (live : s.ms = none) (dst src : GPR) :
    step (move dst src) s = {s with
      regs := s.regs.set dst (s.regs.get src)
      rip := s.rip + 3#64} := by
  simp [move, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView]

theorem step_loadWord (s : Cpu) (live : s.ms = none) (dst base : GPR) (disp : Val) (len : Nat) :
    step (loadWord dst base disp len) s = {s with
      regs := s.regs.set dst (s.mem.readSize .q (s.regs.get base + disp))
      rip := s.rip + BitVec.ofNat 64 len} := by
  rw [loadWord, step_mov_reg_mem _ _ _ live rfl]
  simp [adr, Ea.addr, Ea.offset, Value.writeView]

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

def pushSaves (s : Cpu) : Mem :=
  let sp := s.regs.get .rsp
  let m := s.mem.writeSize .q (sp - 8#64) (s.regs.get .rbx)
  let m := m.writeSize .q (sp - 16#64) (s.regs.get .rbp)
  let m := m.writeSize .q (sp - 24#64) (s.regs.get .r12)
  let m := m.writeSize .q (sp - 32#64) (s.regs.get .r13)
  let m := m.writeSize .q (sp - 40#64) (s.regs.get .r14)
  m.writeSize .q (sp - 48#64) (s.regs.get .r15)

def privateStack (s : Cpu) : Val := s.regs.get .rsp - 1368#64

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem prologue_state (s : Cpu) (live : s.ms = none) :
    let staged := executeLinear prologue s
    staged.rip = s.rip + 41#64 ∧ staged.ms = none ∧ staged.flags.df = s.flags.df ∧
    staged.regs.get .rsp = privateStack s ∧ staged.mem = pushSaves s ∧
    staged.regs.get .rbx = s.regs.get .rdi ∧ staged.regs.get .rbp = s.regs.get .rsi ∧
    staged.regs.get .r12 = s.regs.get .rdx ∧ staged.regs.get .r13 = s.regs.get .rcx ∧
    staged.regs.get .r14 = (pushSaves s).readSize .q (s.regs.get .rdi + 544#64) ∧
    staged.regs.get .r15 = (pushSaves s).readSize .q (s.regs.get .rdx + 16#64) := by
  simp [executeLinear, prologue, step_save, step_reserve, step_move, step_loadWord, live,
    privateStack, pushSaves, Flags.sub, Flags.subResult, Flags.fromResult, BitVec.add_assoc,
    BitVec.sub_eq_add_neg, Regs.get_set_ne]

def sealedHeader (s : Cpu) : Mem :=
  let sp := s.regs.get .rsp
  let m := s.mem.writeSize .q (sp + 16#64) (s.regs.get .r15)
  let m := m.writeSize .q sp 1304#64
  m.writeSize .q (sp + 8#64) 24#64

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem copy_arguments (s : Cpu) (live : s.ms = none) :
    let staged := executeLinear prepareCopy s
    staged.rip = s.rip + 41#64 ∧ staged.ms = none ∧ staged.flags.df = s.flags.df ∧
    staged.regs.get .rsp = s.regs.get .rsp ∧ staged.mem = sealedHeader s ∧
    staged.regs.get .rbx = s.regs.get .rbx ∧ staged.regs.get .rbp = s.regs.get .rbp ∧
    staged.regs.get .r12 = s.regs.get .r12 ∧ staged.regs.get .r13 = s.regs.get .r13 ∧
    staged.regs.get .r14 = s.regs.get .r14 ∧ staged.regs.get .r15 = s.regs.get .r15 ∧
    staged.regs.get .rdi = s.regs.get .rsp + 24#64 ∧
    staged.regs.get .rsi = s.regs.get .r12 + (sealedHeader s).readSize .q (s.regs.get .r12 + 8#64) +
      s.regs.get .r14 ∧ staged.regs.get .rdx = s.regs.get .r15 := by
  simp [executeLinear, prepareCopy, step_putRegister, step_putImmediate, step_loadWord,
    step_addWord, step_pointer, step_move, live, sealedHeader, Flags.add, Flags.addResult,
    Flags.fromResult, BitVec.add_assoc, Regs.get_set_ne]
  simp only [← BitVec.add_assoc]
  exact congrArg (· + s.regs.get .r14) (BitVec.add_comm _ _)

set_option maxRecDepth 10000 in
theorem open_arguments (s : Cpu) (live : s.ms = none) :
    let staged := executeLinear prepareOpen s
    staged.rip = s.rip + 20#64 ∧ staged.ms = none ∧ staged.flags.df = s.flags.df ∧
    staged.regs.get .rsp = s.regs.get .rsp ∧ staged.mem = s.mem ∧
    staged.regs.get .rdi = s.regs.get .rbp ∧ staged.regs.get .rsi = s.regs.get .rbx + 16#64 ∧
    staged.regs.get .rdx = s.regs.get .rsp ∧ staged.regs.get .rcx = s.regs.get .rbx + 528#64 ∧
    staged.regs.get .r8 = s.regs.get .r13 := by
  simp [executeLinear, prepareOpen, step_move, step_pointer, live, BitVec.add_assoc,
    Regs.get_set_ne]

end Discv5.MessageDecrypt.X86_64
