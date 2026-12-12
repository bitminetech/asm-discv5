import ImportedProofs.Discv5ChallengeNew.X86_64.Input
import X86.Theorems

namespace Discv5.ChallengeNew.X86_64

open X86

def save (reg : GPR) (len : Nat) : Instr := ⟨.push .q (.reg reg), len⟩

def reserve : Instr := ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩

def move (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩

def loadWord (dst src : GPR) (disp : Val) : Instr :=
  ⟨.mov .q (.reg dst) (.mem {base := some src, disp := disp}), 4⟩

def pointer (dst src : GPR) (disp : Val) (len : Nat) : Instr :=
  ⟨.lea .q dst {base := some src, disp := disp}, len⟩

def literal (reg : GPR) (value : Val) : Instr := ⟨.mov .d (.reg reg) (.imm value), 5⟩

def prologue : List Instr :=
  [save .rbx 1, save .rbp 1, save .r12 2, save .r13 2, save .r14 2, save .r15 2,
   reserve, move .r15 .rdi, move .rbx .rsi, loadWord .r12 .r15 8, pointer .r13 .r15 136 7,
   move .rdi .rbx, pointer .rsi .r13 40 4, literal .rdx 32]

def executeLinear (code : List Instr) (s : Cpu) : Cpu := code.foldl (fun c i => step i c) s

theorem prologue_decodes : (offsets.take 14).map fetchAt = prologue.map some := by
  decide +kernel

attribute [local irreducible] Mem.readSize Mem.writeSize

theorem step_save (s : Cpu) (live : s.ms = none) (r : GPR) (len : Nat) :
    step (save r len) s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (s.regs.get r)
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [save, step_push_reg _ _ live, Size.bytes, Cpu.getReg]

theorem step_reserve (s : Cpu) (live : s.ms = none) :
    step reserve s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
      rip := s.rip + 4#64
      flags := Flags.sub .q (s.regs.get .rsp) 8#64 s.flags} := by
  simp [reserve, step_sub_reg_imm _ _ _ live, Cpu.getReg, Value.writeView, Flags.subResult]

theorem step_move (s : Cpu) (live : s.ms = none) (dst src : GPR) :
    step (move dst src) s = {s with regs := s.regs.set dst (s.regs.get src), rip := s.rip + 3#64} := by
  simp [move, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView]

theorem step_loadWord (s : Cpu) (live : s.ms = none) (dst src : GPR) (disp : Val) :
    step (loadWord dst src disp) s = {s with
      regs := s.regs.set dst (s.mem.readSize .q (s.regs.get src + disp)),
      rip := s.rip + 4#64} := by
  rw [loadWord, step_mov_reg_mem _ _ _ live rfl]
  simp [Ea.addr, Ea.offset, Value.writeView]

theorem step_pointer (s : Cpu) (live : s.ms = none) (dst src : GPR) (disp : Val) (len : Nat) :
    step (pointer dst src disp len) s = {s with
      regs := s.regs.set dst (s.regs.get src + disp), rip := s.rip + BitVec.ofNat 64 len} := by
  simp [pointer, step, Cpu.stopped, live, Cpu.setReg, Cpu.setRip, Ea.offset, Value.writeView]

theorem step_literal (s : Cpu) (live : s.ms = none) (reg : GPR) (value : Val) :
    step (literal reg value) s = {s with
      regs := s.regs.set reg (Value.trunc .d value), rip := s.rip + 5#64} := by
  simp [literal, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView, Value.trunc, BitVec.and_assoc]

def pushSaves (s : Cpu) : Mem :=
  let sp := (s.regs.get .rsp)
  let m := s.mem.writeSize .q (sp - 8#64) (s.regs.get .rbx)
  let m := m.writeSize .q (sp - 16#64) (s.regs.get .rbp)
  let m := m.writeSize .q (sp - 24#64) (s.regs.get .r12)
  let m := m.writeSize .q (sp - 32#64) (s.regs.get .r13)
  let m := m.writeSize .q (sp - 40#64) (s.regs.get .r14)
  m.writeSize .q (sp - 48#64) (s.regs.get .r15)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
theorem prologue_state (s : Cpu) (live : s.ms = none) :
    let t := executeLinear prologue s
    t.rip = s.rip + 43#64 ∧ t.ms = none ∧ t.flags.df = s.flags.df ∧
    (t.regs.get .rsp) = (s.regs.get .rsp) - 56#64 ∧ t.mem = pushSaves s ∧
    (t.regs.get .r15) = scratch s ∧ (t.regs.get .rbx) = challenge s ∧
    (t.regs.get .r12) = (pushSaves s).readSize .q (rootAddress s) ∧
    (t.regs.get .r13) = scratch s + 136#64 ∧
    (t.regs.get .rdi) = challenge s ∧ (t.regs.get .rsi) = senderAddress s ∧ (t.regs.get .rdx) = 32#64 := by
  simp [executeLinear, prologue, step_save, step_reserve, step_move, step_loadWord, step_pointer,
    step_literal, live, pushSaves, scratch, challenge, rootAddress, senderAddress, Flags.sub,
    Flags.subResult, Flags.fromResult, BitVec.add_assoc, BitVec.sub_eq_add_neg, Regs.get_set_ne, Regs.get_set_same]
  simp [Regs.get, Value.trunc, Size.mask]

end Discv5.ChallengeNew.X86_64
