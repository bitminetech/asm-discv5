import Proofs.Discv5ShellReceiveMacOSX86Linked

namespace Discv5.ShellReceive.MacOS.X86_64
open X86

def atStack (offset : Val) : Ea := {base := some .rsp, disp := offset}

structure StackWrite where
  width : Size
  offset : Val
  source : Sum Val GPR
  length : Nat

def StackWrite.instruction (w : StackWrite) : Instr :=
  ⟨.mov w.width (.mem (atStack w.offset))
    (match w.source with | .inl value => .imm value | .inr reg => .reg reg), w.length⟩

def StackWrite.value (w : StackWrite) (s : Cpu) : Val :=
  w.source.elim id s.regs.get

def StackWrite.effect (w : StackWrite) (s : Cpu) : Cpu :=
  {s with
    rip := s.rip + BitVec.ofNat 64 w.length
    mem := s.mem.writeSize w.width (s.regs.rsp + w.offset) (Value.trunc w.width (w.value s))}

def timerFields : List StackWrite :=
  [⟨.q, 16, .inl 1, 9⟩, ⟨.w, 24, .inl 65529, 7⟩, ⟨.w, 26, .inl 81, 7⟩,
   ⟨.d, 28, .inl 392, 8⟩, ⟨.q, 32, .inr .r15, 5⟩, ⟨.q, 40, .inl 0, 9⟩,
   ⟨.q, 48, .inl 0, 9⟩, ⟨.q, 56, .inl 0, 9⟩]

def timerWrites : List Instr := timerFields.map StackWrite.instruction

def timerArguments : List Instr :=
  [⟨.mov .d (.reg .rdi) (.mem (atStack 160)), 7⟩,
   ⟨.lea .q .rsi (atStack 16), 5⟩,
   ⟨.mov .d (.reg .rdx) (.imm 1), 5⟩,
   ⟨.lea .q .rcx (atStack 64), 5⟩,
   ⟨.mov .d (.reg .r8) (.imm 1), 6⟩,
   ⟨.mov .d (.reg .r9) (.imm 1), 6⟩,
   ⟨.mov .q (.mem (atStack 0)) (.imm 0), 8⟩]

theorem timer_decoded :
    ((linkedSites.drop 39).take 15).map Prod.snd = timerWrites ++ timerArguments := by
  decide +kernel

def timerRecord (m : Mem) (stack deadline : Val) : Mem :=
  let ident := m.writeSize .q (stack + 16) 1
  let filter := ident.writeSize .w (stack + 24) 65529
  let flags := filter.writeSize .w (stack + 26) 81
  let timerFlags := flags.writeSize .d (stack + 28) 392
  let deadline := timerFlags.writeSize .q (stack + 32) deadline
  let userData := deadline.writeSize .q (stack + 40) 0
  let ext := userData.writeSize .q (stack + 48) 0
  ext.writeSize .q (stack + 56) 0

theorem stack_immediate (s : Cpu) (width : Size) (offset value : Val) (length : Nat) (live : s.ms = none) :
    step ⟨.mov width (.mem (atStack offset)) (.imm value), length⟩ s =
      {s with
        rip := s.rip + BitVec.ofNat 64 length
        mem := s.mem.writeSize width (s.regs.rsp + offset) (Value.trunc width value)} := by
  simp [atStack, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Regs.get]

theorem stack_register (s : Cpu) (width : Size) (offset : Val) (reg : GPR) (length : Nat)
    (live : s.ms = none) :
    step ⟨.mov width (.mem (atStack offset)) (.reg reg), length⟩ s =
      {s with
        rip := s.rip + BitVec.ofNat 64 length
        mem := s.mem.writeSize width (s.regs.rsp + offset) (Value.trunc width (s.regs.get reg))} := by
  simp [atStack, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Cpu.getReg, Regs.get]

theorem StackWrite.execution (write : StackWrite) (s : Cpu) (live : s.ms = none) :
    step write.instruction s = write.effect s := by
  obtain ⟨width, offset, source, length⟩ := write
  cases source with
  | inl imm => exact stack_immediate s width offset imm length live
  | inr reg => exact stack_register s width offset reg length live

theorem run_stack_writes (writes : List StackWrite) (s : Cpu) (live : s.ms = none) :
    (writes.map StackWrite.instruction).foldl (fun t ins => step ins t) s =
      writes.foldl (fun t write => write.effect t) s := by
  induction writes generalizing s with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.map_cons, List.foldl_cons, head.execution s live]
    exact ih (head.effect s) live

set_option maxRecDepth 2048 in
theorem timer_writes (s : Cpu) (live : s.ms = none) :
    timerWrites.foldl (fun t ins => step ins t) s =
      {s with rip := s.rip + 63, mem := timerRecord s.mem s.regs.rsp s.regs.r15} := by
  rw [timerWrites, run_stack_writes timerFields s live]
  have full (x : Val) : Value.trunc .q x = x := BitVec.and_allOnes
  simp only [timerFields, List.foldl_cons, List.foldl_nil, StackWrite.effect, StackWrite.value,
    Sum.elim, id_eq, Regs.get, timerRecord, BitVec.add_assoc, BitVec.reduceAdd, full]
  simp only [Value.trunc, Size.mask, BitVec.reduceAnd]
  rfl

theorem stack_load32 (s : Cpu) (reg : GPR) (offset : Val) (length : Nat) (live : s.ms = none) :
    step ⟨.mov .d (.reg reg) (.mem (atStack offset)), length⟩ s =
      {s with
        rip := s.rip + BitVec.ofNat 64 length
        regs := s.regs.set reg (Value.trunc .d (s.mem.readSize .d (s.regs.rsp + offset)))} := by
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Ea.addr, Ea.offset, atStack, Regs.get, Value.writeView, Cpu.readMem]

theorem stack_address (s : Cpu) (reg : GPR) (offset : Val) (length : Nat) (live : s.ms = none) :
    step ⟨.lea .q reg (atStack offset), length⟩ s =
      {s with
        rip := s.rip + BitVec.ofNat 64 length
        regs := s.regs.set reg (s.regs.rsp + offset)} := by
  simp [step, Cpu.stopped, live, Cpu.setRip, Cpu.setReg, atStack, Ea.offset, Regs.get,
    Value.writeView]

theorem argument_immediate32 (s : Cpu) (reg : GPR) (value : Val) (length : Nat) (live : s.ms = none) :
    step ⟨.mov .d (.reg reg) (.imm value), length⟩ s =
      {s with
        rip := s.rip + BitVec.ofNat 64 length
        regs := s.regs.set reg (Value.trunc .d value)} := by
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Value.writeView]

def preparedTimerArguments (s : Cpu) : Cpu :=
  {s with
    rip := s.rip + 42
    regs := {s.regs with
      rdi := Value.trunc .d (s.mem.readSize .d (s.regs.rsp + 160))
      rsi := s.regs.rsp + 16
      rdx := 1
      rcx := s.regs.rsp + 64
      r8 := 1
      r9 := 1}
    mem := s.mem.writeSize .q s.regs.rsp 0}

set_option maxRecDepth 2048 in
theorem timer_arguments (s : Cpu) (live : s.ms = none) :
    timerArguments.foldl (fun t ins => step ins t) s = preparedTimerArguments s := by
  simp only [timerArguments, List.foldl_cons, List.foldl_nil]
  simp only [stack_load32, argument_immediate32, stack_address, stack_immediate, live,
    Regs.set, preparedTimerArguments, BitVec.add_assoc, BitVec.reduceAdd]
  rw [show s.regs.rsp + (0 : Val) = s.regs.rsp from BitVec.add_zero _, show Value.trunc .d 1 = 1 by decide +kernel,
    show Value.trunc .q (0 : Val) = 0 by decide +kernel]
  rfl

end Discv5.ShellReceive.MacOS.X86_64
