import ImportedProofs.Discv5PacketDecode.X86_64.Version

namespace Discv5.PacketDecode.X86_64

open X86

def setCount (dst : GPR) (value : Val) : Instr := ⟨.mov .d (.reg dst) (.imm value), 5⟩

def setNonceArguments : List Instr :=
  [loadHeaderByte .rax 8, putWord .rsp 1040 (.reg .rax) 8,
   putWord .r12 32 (.reg .rax) 5, pointer .rdi .r12 16 5, pointer .rsi .r15 9 4, setCount .rdx 12]

def loadAuthHigh : Instr := ⟨.shift .shl .d (.reg .rax) (.imm8 8), 3⟩

def combineAuth : Instr := ⟨.bin .or .d (.reg .rax) (.reg .rcx), 2⟩

def authLengthPrefix : List Instr :=
  [loadHeaderByte .rax 21, loadHeaderByte .rcx 22, loadAuthHigh, combineAuth,
   putWord .rsp 1048 (.reg .rax) 8, pointer .rcx .r14 (-39) 4]

set_option maxRecDepth 12000 in
theorem static_fields_decoded :
    [254, 259, 267, 272, 277, 281].map (decode archiveTemplate) = setNonceArguments.map some ∧
    [291, 296, 301, 304, 306, 314].map (decode archiveTemplate) = authLengthPrefix.map some := by
  decide +kernel

private theorem count_loaded (s : Cpu) (live : s.ms = none) (dst : GPR) (value : Val) :
    step (setCount dst value) s = {s with
      regs := s.regs.set dst (Value.trunc .d value)
      rip := s.rip + 5#64} := by
  rw [setCount, step_mov_reg_imm _ _ _ live]
  simp [Value.writeView, Value.trunc, BitVec.and_assoc]

def flagValue (s : Cpu) : Val := Value.zext .b (s.mem.readSize .b (s.regs.get .r15 + 8#64))

def savedFlag (s : Cpu) : Mem :=
  (s.mem.writeSize .q (s.regs.get .rsp + 1040#64) (flagValue s)).writeSize
    .q (s.regs.get .r12 + 32#64) (flagValue s)

theorem nonce_args (s : Cpu) (live : s.ms = none) :
    let out := runLinear setNonceArguments s
    out.rip = s.rip + 32#64 ∧ out.ms = none ∧ out.mem = savedFlag s ∧
    out.regs.get .rdi = s.regs.get .r12 + 16#64 ∧
    out.regs.get .rsi = s.regs.get .r15 + 9#64 ∧ out.regs.get .rdx = 12#64 ∧
    out.regs.get .r12 = s.regs.get .r12 ∧ out.regs.get .r14 = s.regs.get .r14 ∧
    out.regs.get .r15 = s.regs.get .r15 ∧ out.regs.get .rsp = s.regs.get .rsp := by
  have mask : Size.b.mask &&& Size.d.mask = Size.b.mask := by decide
  have count : 12#64 &&& Size.d.mask = 12#64 := by decide
  simp [count, setNonceArguments, runLinear, header_byte_loaded, step_putRegister, step_pointer, count_loaded, live,
    savedFlag, flagValue, Value.writeView, Value.zext, Value.trunc, BitVec.and_assoc, mask, BitVec.add_assoc]

def authLengthValue (s : Cpu) : Val :=
  let high := Value.zext .b (s.mem.readSize .b (s.regs.get .r15 + 21#64))
  let low := Value.zext .b (s.mem.readSize .b (s.regs.get .r15 + 22#64))
  Value.trunc .d ((high <<< 8#64) ||| low)

private theorem auth_high_effect (s : Cpu) (live : s.ms = none) :
    let out := step loadAuthHigh s
    out.regs = s.regs.set .rax
      (Value.trunc .d (Value.trunc .d (s.regs.get .rax) <<< 8#64)) ∧
    out.rip = s.rip + 3#64 ∧ out.mem = s.mem ∧ out.ms = none := by
  simp [loadAuthHigh, step, Op.lockIllegal, Flags.shiftCount, Cpu.readOperand,
    Cpu.writeOperand, Cpu.undefBit, Oracle.draw, Cpu.stopped, Cpu.setReg, Cpu.getReg,
    Cpu.setFlags, Cpu.setRip, Value.writeView, Value.trunc, BitVec.and_assoc, live]

private theorem auth_or_effect (s : Cpu) (live : s.ms = none) :
    let out := step combineAuth s
    out.regs = s.regs.set .rax (Value.trunc .d (s.getReg .d .rax ||| s.getReg .d .rcx)) ∧
    out.rip = s.rip + 2#64 ∧ out.mem = s.mem ∧ out.ms = none := by
  simp [combineAuth, step, live, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit,
    Oracle.draw, Cpu.stopped, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Value.writeView, wellFormed2, Operand.isMem]

theorem auth_length_state (s : Cpu) (live : s.ms = none) :
    let out := runLinear authLengthPrefix s
    out.rip = s.rip + 27#64 ∧ out.ms = none ∧
    out.regs.get .rax = authLengthValue s ∧ out.regs.get .rcx = s.regs.get .r14 - 39#64 ∧
    out.mem = s.mem.writeSize .q (s.regs.get .rsp + 1048#64) (authLengthValue s) ∧
    out.regs.get .r12 = s.regs.get .r12 ∧ out.regs.get .r14 = s.regs.get .r14 ∧
    out.regs.get .r15 = s.regs.get .r15 ∧ out.regs.get .rsp = s.regs.get .rsp := by
  let bytes := runLinear [loadHeaderByte .rax 21, loadHeaderByte .rcx 22] s
  let shifted := step loadAuthHigh bytes
  let joined := step combineAuth shifted
  have bytesEq : bytes = {s with
    regs := (s.regs.set .rax (Value.writeView .d (s.regs.get .rax)
      (Value.zext .b (s.mem.readSize .b (s.regs.get .r15 + 21#64))))).set .rcx
      (Value.writeView .d (s.regs.get .rcx)
        (Value.zext .b (s.mem.readSize .b (s.regs.get .r15 + 22#64))))
    rip := s.rip + 10#64} := by
    simp [bytes, runLinear, header_byte_loaded, live, Regs.get_set_ne, BitVec.add_assoc]
  have sh := auth_high_effect bytes (by rw [bytesEq]; exact live)
  change shifted.regs = _ ∧ shifted.rip = _ ∧ shifted.mem = _ ∧ shifted.ms = _ at sh
  have cm := auth_or_effect shifted sh.2.2.2
  change joined.regs = _ ∧ joined.rip = _ ∧ joined.mem = _ ∧ joined.ms = _ at cm
  have masks : Size.b.mask &&& Size.d.mask = Size.b.mask := by decide
  have value : Value.trunc .d (shifted.getReg .d .rax ||| shifted.getReg .d .rcx) =
      authLengthValue s := by
    rw [Cpu.getReg, Cpu.getReg, sh.1, bytesEq]
    simp [authLengthValue, Regs.get_set_ne, Value.writeView, Value.zext, Value.trunc, BitVec.and_assoc, masks]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp [BitVec.getLsbD_and, BitVec.getLsbD_or]
    by_cases small : i < 32 <;> simp [small]
  have joinedLive := cm.2.2.2
  rw [show runLinear authLengthPrefix s =
    runLinear [putWord .rsp 1048 (.reg .rax) 8, pointer .rcx .r14 (-39) 4] joined from rfl]
  simp [runLinear, step_putRegister, step_pointer, joinedLive, cm, sh, bytesEq, value,
    Regs.get_set_ne, BitVec.add_assoc, BitVec.sub_eq_add_neg]

end Discv5.PacketDecode.X86_64
