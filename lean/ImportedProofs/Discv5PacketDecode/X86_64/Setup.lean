import ImportedProofs.Discv5PacketDecode.X86_64.Image
import X86.Theorems

namespace Discv5.PacketDecode.X86_64

open X86

def adr (reg : GPR) (disp : Val) : Ea := {base := some reg, disp := disp}

def save (reg : GPR) (len : Nat) : Instr := ⟨.push .q (.reg reg), len⟩

def reserve : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 1064), 7⟩

def move (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩

def loadWord (dst base : GPR) (disp : Val) (len : Nat) : Instr :=
  ⟨.mov .q (.reg dst) (.mem (adr base disp)), len⟩

def prologue : List Instr :=
  [save .rbx 1, save .rbp 1, save .r12 2, save .r13 2, save .r14 2, save .r15 2,
   reserve, move .rbx .rdi, move .rbp .rsi, move .r12 .rdx, loadWord .r14 .rbx 16 4]

set_option maxRecDepth 8192 in
theorem prologue_decodes :
    (offsets.take 11).map (decode archiveTemplate) = prologue.map some := by
  decide +kernel

def runLinear (code : List Instr) (s : Cpu) : Cpu := code.foldl (fun c i => step i c) s

attribute [local irreducible] Mem.readSize Mem.writeSize

theorem step_save (s : Cpu) (live : s.ms = none) (r : GPR) (len : Nat) :
    step (save r len) s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.regs.get r)
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [save, step_push_reg _ _ live, Size.bytes, Cpu.getReg]

theorem step_reserve (s : Cpu) (live : s.ms = none) :
    step reserve s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp - 1064#64)
      rip := s.rip + 7#64
      flags := Flags.sub .q (s.regs.get .rsp) 1064#64 s.flags} := by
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

def savedMemory (s : Cpu) : Mem :=
  let sp := s.regs.get .rsp
  let m := s.mem.writeSize .q (sp - 8#64) (s.regs.get .rbx)
  let m := m.writeSize .q (sp - 16#64) (s.regs.get .rbp)
  let m := m.writeSize .q (sp - 24#64) (s.regs.get .r12)
  let m := m.writeSize .q (sp - 32#64) (s.regs.get .r13)
  let m := m.writeSize .q (sp - 40#64) (s.regs.get .r14)
  m.writeSize .q (sp - 48#64) (s.regs.get .r15)

def privateStack (s : Cpu) : Val := s.regs.get .rsp - 1112#64

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem prologue_state (s : Cpu) (live : s.ms = none) :
    let out := runLinear prologue s
    out.rip = s.rip + 30#64 ∧ out.ms = none ∧ out.flags.df = s.flags.df ∧
    out.regs.get .rsp = privateStack s ∧ out.mem = savedMemory s ∧
    out.regs.get .rbx = s.regs.get .rdi ∧ out.regs.get .rbp = s.regs.get .rsi ∧
    out.regs.get .r12 = s.regs.get .rdx ∧
    out.regs.get .r14 = (savedMemory s).readSize .q (s.regs.get .rdi + 16#64) := by
  simp [runLinear, prologue, step_save, step_reserve, step_move, step_loadWord, live,
    privateStack, savedMemory, Flags.sub, Flags.subResult, Flags.fromResult, BitVec.add_assoc,
    BitVec.sub_eq_add_neg, Regs.get_set_ne]

end Discv5.PacketDecode.X86_64
