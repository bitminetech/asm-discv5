import ImportedProofs.Discv5ReseedX86_64.Image

namespace Discv5.Reseed.X86_64
open X86
set_option maxRecDepth 16384
set_option maxHeartbeats 3600000
set_option cbv.warning false

def adr (reg : GPR) (disp : Val) : Ea := {base := some reg, disp := disp}
def save (r : GPR) (width : Nat) : Instr := ⟨.push .q (.reg r), width⟩
def allocate : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 104), 4⟩
def move (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩
def header (disp value : Val) (width : Nat) : Instr :=
  ⟨.mov .q (.mem (adr .rsp disp)) (.imm value), width⟩
def load (src : GPR) (disp : Val) (width : Nat) : Instr :=
  ⟨.mov .q (.reg .rax) (.mem (adr src disp)), width⟩
def store (disp : Val) : Instr := ⟨.mov .q (.mem (adr .rsp disp)) (.reg .rax), 5⟩
def lea : Instr := ⟨.lea .q .rsi (adr .rbx 112), 4⟩

def setupInstructions : List Instr :=
  [save .rbx 1, save .rbp 1, save .r12 2, save .r13 2, save .r14 2, save .r15 2,
   allocate, move .rbx .rdi, header 0 88 8, header 8 24 9, header 16 64 9,
   load .rbx 112 4, store 24, load .rbx 120 4, store 32, load .rbx 128 7, store 40, load .rbx 136 7, store 48,
   load .rsi 0 3, store 56, load .rsi 8 4, store 64, load .rsi 16 4, store 72, load .rsi 24 4, store 80,
   move .rdi .rsp, lea]

theorem setup_decode : (offsets.take 29).map (decode archive) = setupInstructions.map some := by cbv

def setup (s : Cpu) : Cpu := setupInstructions.foldl (fun c i => X86.step i c) s

attribute [local irreducible] Mem.readSize Mem.writeSize

theorem save_step (s : Cpu) (live : s.ms = none) (r : GPR) (width : Nat) :
    X86.step (save r width) s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.regs.get r)
      rip := s.rip + BitVec.ofNat 64 width} := by
  simp [save, X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.push,
    Cpu.writeMem, Cpu.setReg, Cpu.setRip, Size.bytes, Value.writeView]

theorem allocate_step (s : Cpu) (live : s.ms = none) :
    X86.step allocate s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp - 104#64)
      rip := s.rip + 4#64
      flags := Flags.sub .q (s.regs.get .rsp) 104#64 s.flags} := by
  simp [allocate, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView, Flags.subResult]

theorem move_step (s : Cpu) (live : s.ms = none) (dst src : GPR) :
    X86.step (move dst src) s = {s with
      regs := s.regs.set dst (s.regs.get src), rip := s.rip + 3#64} := by
  simp [move, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView]

theorem header_step (s : Cpu) (live : s.ms = none) (disp v : Val) (width : Nat) :
    X86.step (header disp v width) s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rsp + disp) v
      rip := s.rip + BitVec.ofNat 64 width} := by
  simp [header, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, adr, Ea.addr, Ea.offset]

theorem load_step (s : Cpu) (live : s.ms = none) (src : GPR) (disp : Val) (width : Nat) :
    X86.step (load src disp width) s = {s with
      regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get src + disp))
      rip := s.rip + BitVec.ofNat 64 width} := by
  simp [load, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.readMem, Cpu.setReg, Cpu.setRip, adr, Ea.addr, Ea.offset, Value.writeView]

theorem store_step (s : Cpu) (live : s.ms = none) (disp : Val) :
    X86.step (store disp) s = {s with
      mem := s.mem.writeSize .q (s.regs.get .rsp + disp) (s.regs.get .rax)
      rip := s.rip + 5#64} := by
  simp [store, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, adr, Ea.addr, Ea.offset]

theorem lea_step (s : Cpu) (live : s.ms = none) :
    X86.step lea s = {s with
      regs := s.regs.set .rsi (s.regs.get .rbx + 112#64), rip := s.rip + 4#64} := by
  simp [lea, X86.step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, adr, Ea.offset, Value.writeView]

theorem setup_regs (s : Cpu) (live : s.ms = none) :
    let entered := setup s
    entered.ms = none ∧ entered.rip = s.rip + 127#64 ∧
    entered.regs.get .rsp = s.regs.get .rsp - 152#64 ∧
    entered.regs.get .rdi = s.regs.get .rsp - 152#64 ∧
    entered.regs.get .rsi = s.regs.get .rdi + 112#64 := by
  simp [setup, setupInstructions, save_step, allocate_step, move_step, header_step,
    load_step, store_step, lea_step, live, BitVec.add_assoc, BitVec.sub_eq_add_neg,
    Regs.get_set_ne]

end Discv5.Reseed.X86_64
