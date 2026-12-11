import ImportedProofs.Discv5HashX86_64.Image

namespace Discv5.Hash.X86_64

open X86

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def adr (reg : GPR) (disp : Val) : Ea := {base := some reg, disp := disp}
def save (reg : GPR) (len : Nat) : Instr := ⟨.push .q (.reg reg), len⟩
def allocate : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 344), 7⟩
def move (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩
def header (disp value : Val) (len : Nat) : Instr :=
  ⟨.mov .q (.mem (adr .rsp disp)) (.imm value), len⟩
def writeCount : Instr := ⟨.mov .q (.mem (adr .rsp 16)) (.reg .rsi), 5⟩
def payload : Instr := ⟨.lea .q .rdi (adr .rsp 24), 5⟩

def setupInstructions : List Instr :=
  [save .rbx 1, save .rbp 1, save .r12 2, save .r13 2, save .r14 2, save .r15 2,
   allocate, move .rbx .rdx, move .rbp .rcx, header 0 328 8, header 8 24 9,
   writeCount, move .rcx .rsi, move .rsi .rdi, payload]

def setup (s : Cpu) : Cpu := setupInstructions.foldl (fun c i => X86.step i c) s

set_option cbv.warning false in
theorem setup_decode :
    (offsets.take 15).map (decode archive) = setupInstructions.map some := by cbv

theorem copy_decode : decode archive 56 = some Discv5.Copy.X86_64.copyBytes := rfl
theorem copy_path_exit : decode archive 58 = some (move .rdi .rsp) := rfl

attribute [local irreducible] Mem.readSize Mem.writeSize

theorem save_step (s : Cpu) (live : s.ms = none) (r : GPR) (len : Nat) :
    X86.step (save r len) s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.regs.get r)
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [save, X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.push,
    Cpu.writeMem, Cpu.setReg, Cpu.setRip, Size.bytes, Value.writeView]

theorem allocate_step (s : Cpu) (live : s.ms = none) :
    X86.step allocate s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp - 344#64)
      rip := s.rip + 7#64
      flags := Flags.sub .q (s.regs.get .rsp) 344#64 s.flags} := by
  simp [allocate, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Flags.subResult]

theorem move_step (s : Cpu) (live : s.ms = none) (dst src : GPR) :
    X86.step (move dst src) s = {s with
      regs := s.regs.set dst (s.regs.get src), rip := s.rip + 3#64} := by
  simp [move, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView]

theorem header_step (s : Cpu) (live : s.ms = none) (disp value : Val) (len : Nat) :
    X86.step (header disp value len) s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rsp + disp) value
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [header, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, adr, Ea.addr, Ea.offset]

theorem count_step (s : Cpu) (live : s.ms = none) :
    X86.step writeCount s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rsp + 16#64) (s.regs.get .rsi)
      rip := s.rip + 5#64} := by
  simp [writeCount, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, adr, Ea.addr, Ea.offset]

theorem payload_step (s : Cpu) (live : s.ms = none) :
    X86.step payload s = {s with
      regs := s.regs.set .rdi (s.regs.get .rsp + 24#64), rip := s.rip + 5#64} := by
  simp [payload, X86.step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, adr, Ea.offset, Value.writeView]

theorem setup_regs (s : Cpu) (live : s.ms = none) :
    let prepared := setup s
    prepared.ms = none ∧ prepared.rip = s.rip + 56#64 ∧ prepared.flags.df = s.flags.df ∧
    prepared.regs.get .rsp = s.regs.get .rsp - 392#64 ∧
    prepared.regs.get .rdi = s.regs.get .rsp - 368#64 ∧
    prepared.regs.get .rsi = s.regs.get .rdi ∧ prepared.regs.get .rcx = s.regs.get .rsi ∧
    prepared.regs.get .rbx = s.regs.get .rdx ∧ prepared.regs.get .rbp = s.regs.get .rcx := by
  simp [setup, setupInstructions, save_step, allocate_step, move_step, header_step, count_step,
    payload_step, live, Flags.sub, Flags.subResult, Flags.fromResult, BitVec.add_assoc, BitVec.sub_eq_add_neg,
    Regs.get_set_ne]

def localBase (s : Cpu) : Val := s.regs.get .rsp - 392#64

def savedMemory (s : Cpu) : Mem :=
  let sp := localBase s
  let m := s.mem.writeSize .q (sp + 384#64) (s.regs.get .rbx)
  let m := m.writeSize .q (sp + 376#64) (s.regs.get .rbp)
  let m := m.writeSize .q (sp + 368#64) (s.regs.get .r12)
  let m := m.writeSize .q (sp + 360#64) (s.regs.get .r13)
  let m := m.writeSize .q (sp + 352#64) (s.regs.get .r14)
  m.writeSize .q (sp + 344#64) (s.regs.get .r15)

def preparedMemory (s : Cpu) : Mem :=
  let sp := localBase s
  let m := (savedMemory s).writeSize .q sp 328#64
  let m := m.writeSize .q (sp + 8#64) 24#64
  m.writeSize .q (sp + 16#64) (s.regs.get .rsi)

theorem setup_memory (s : Cpu) (live : s.ms = none) :
    (setup s).mem = preparedMemory s := by
  simp [setup, setupInstructions, save_step, allocate_step, move_step,
    header_step, count_step, payload_step, live, preparedMemory, savedMemory,
    localBase, BitVec.add_assoc, BitVec.sub_eq_add_neg, Regs.get_set_ne]

end Discv5.Hash.X86_64
