import ImportedProofs.Discv5PacketDecode.X86_64.Protocol

namespace Discv5.PacketDecode.X86_64

open X86

def loadHeaderByte (dst : GPR) (off : Val) : Instr :=
  ⟨.movx .zero .d .b dst (.mem (adr .r15 off)), 5⟩

def shiftVersionHigh : Instr := ⟨.shift .shl .d (.reg .rcx) (.imm8 8), 3⟩
def combineVersion : Instr := ⟨.bin .or .d (.reg .rcx) (.reg .rdx), 2⟩
def rejectVersion : Instr := ⟨.jcc .e 482, 6⟩

set_option maxRecDepth 9000 in
theorem version_decodes :
    [233, 238, 243, 246, 248].map (decode archiveTemplate) =
      [loadHeaderByte .rcx 6, loadHeaderByte .rdx 7,
        shiftVersionHigh, combineVersion, rejectVersion].map some := by
  decide +kernel

theorem header_byte_loaded (s : Cpu) (live : s.ms = none) (dst : GPR) (off : Val) :
    step (loadHeaderByte dst off) s = {s with
      regs := s.regs.set dst (Value.writeView .d (s.regs.get dst)
        (Value.zext .b (s.mem.readSize .b (s.regs.get .r15 + off))))
      rip := s.rip + 5#64} := by
  rw [loadHeaderByte, step_movx_memsrc _ _ _ _ _ live rfl]
  simp [adr, Ea.addr, Ea.offset, Cpu.readMem]

theorem shift_version_state (s : Cpu) (live : s.ms = none) :
    let out := step shiftVersionHigh s
    out.regs = s.regs.set .rcx
      (Value.trunc .d (Value.trunc .d (s.regs.get .rcx) <<< 8#64)) ∧
    out.rip = s.rip + 3#64 ∧ out.mem = s.mem ∧ out.ms = none := by
  simp [shiftVersionHigh, step, Op.lockIllegal, Flags.shiftCount,
    Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit, Oracle.draw, Cpu.stopped,
    Cpu.setReg, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Value.writeView, Value.trunc,
    BitVec.and_assoc, live]

theorem combine_version_state (s : Cpu) (live : s.ms = none) :
    let value := s.getReg .d .rcx ||| s.getReg .d .rdx
    let out := step combineVersion s
    out.flags.zf = (Value.trunc .d value == 0#64) ∧
    out.rip = s.rip + 2#64 ∧ out.mem = s.mem ∧ out.ms = none ∧
    out.regs = s.regs.set .rcx (Value.trunc .d value) := by
  simp [combineVersion, step, live, Op.lockIllegal, Cpu.readOperand, Cpu.writeOperand,
    Cpu.undefBit, Oracle.draw, Cpu.stopped, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
    Flags.logic, Flags.fromResult, Value.isZero, wellFormed2, Operand.isMem, Value.writeView,
    Value.trunc, BitVec.and_assoc]

def versionLanes (s : Cpu) : Val :=
  let high := Value.zext .b (s.mem.readSize .b (s.regs.get .r15 + 6#64))
  let low := Value.zext .b (s.mem.readSize .b (s.regs.get .r15 + 7#64))
  Value.trunc .d ((high <<< 8#64) ||| low)

private theorem read_byte_size (m : Mem) (p : Val) :
    m.readSize .b p = (m.read p).setWidth 64 := by
  change ((0#64 <<< 8) ||| (m.read p).setWidth 64) = _
  simp

private theorem mask_bit (size : Size) (i : Nat) (inside : i < size.bits) :
    size.mask.getLsbD i = true := by
  have shape : size.mask = BitVec.ofNat 64 (2^size.bits - 1) := by cases size <;> decide
  have width : size.bits ≤ 64 := by cases size <;> decide
  rw [shape, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  simp [inside, show i < 64 by omega]

private theorem mask_index (size : Size) (i : Nat) (width : i < 64) (span : i < size.bits) :
    size.mask[i]'width = true :=
  mask_bit size i span

theorem version_lanes_zero (s : Cpu) :
    versionLanes s = 0#64 ↔
      s.mem.read (s.regs.get .r15 + 6#64) = 0#8 ∧
      s.mem.read (s.regs.get .r15 + 7#64) = 0#8 := by
  constructor
  · intro zero
    constructor
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have bit := congrArg (fun v : Val => v.getLsbD (i + 8)) zero
      have span : i + 8 < 32 := by omega
      have inside : i + 8 < 64 := by omega
      have outside : ¬ i + 8 < 8 := by omega
      simpa [versionLanes, read_byte_size, Value.zext, Value.trunc, inside, outside, hi, mask_index .b i (by omega) hi, mask_index .d (i + 8) inside span] using bit
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have bit := congrArg (fun v : Val => v.getLsbD i) zero
      have span : i < 32 := by omega
      have inside : i < 64 := by omega
      simpa [versionLanes, read_byte_size, Value.zext, Value.trunc, inside, hi, mask_index .b i inside hi, mask_index .d i inside span] using bit
  · rintro ⟨high, low⟩
    simp [versionLanes, read_byte_size, high, low, Value.zext, Value.trunc]

def versionGuard (s : Cpu) : Cpu :=
  runLinear [loadHeaderByte .rcx 6, loadHeaderByte .rdx 7,
    shiftVersionHigh, combineVersion, rejectVersion] s

theorem version_guard_state (base : Val) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = base + 233#64) (reject : canonical (base + 736#64) = true) :
    let out := versionGuard s
    out.rip = (if versionLanes s == 0#64 then base + 736#64 else base + 254#64) ∧
    out.ms = none ∧ out.mem = s.mem ∧
    out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .r15 = s.regs.get .r15 ∧
    out.regs.get .r12 = s.regs.get .r12 ∧ out.regs.get .r14 = s.regs.get .r14 := by
  let words := runLinear [loadHeaderByte .rcx 6, loadHeaderByte .rdx 7] s
  have wordsEq : words = {s with
    regs := (s.regs.set .rcx (Value.writeView .d (s.regs.get .rcx)
      (Value.zext .b (s.mem.readSize .b (s.regs.get .r15 + 6#64))))).set .rdx
      (Value.writeView .d (s.regs.get .rdx)
        (Value.zext .b (s.mem.readSize .b (s.regs.get .r15 + 7#64))))
    rip := base + 243#64} := by
    simp [words, runLinear, header_byte_loaded, live, pc, Regs.get_set_ne, BitVec.add_assoc]
  let shifted := step shiftVersionHigh words
  have sh := shift_version_state words (by rw [wordsEq]; exact live)
  change shifted.regs = _ ∧ shifted.rip = _ ∧ shifted.mem = _ ∧ shifted.ms = _ at sh
  let merged := step combineVersion shifted
  obtain ⟨zf, mergedPC, mergedMem, mergedLive, mergedRegs⟩ := combine_version_state shifted sh.2.2.2
  have target : canonical (merged.rip + 6#64 + 482#64) = true := by
    rw [mergedPC, sh.2.1, wordsEq]
    simpa only [BitVec.add_assoc] using reject
  have br := step_jcc (s := merged) (len := 6) .e 482 mergedLive (fun _ => target)
  change step rejectVersion merged = _ at br
  change (step rejectVersion merged).rip = _ ∧
    (step rejectVersion merged).ms = _ ∧ (step rejectVersion merged).mem = _ ∧
    (step rejectVersion merged).regs.get .rsp = _ ∧ (step rejectVersion merged).regs.get .r15 = _ ∧
    (step rejectVersion merged).regs.get .r12 = _ ∧ (step rejectVersion merged).regs.get .r14 = _
  have masks : Size.b.mask &&& Size.d.mask = Size.b.mask := by decide
  have value : Value.trunc .d (shifted.getReg .d .rcx ||| shifted.getReg .d .rdx) =
      versionLanes s := by
    rw [Cpu.getReg, Cpu.getReg, sh.1, wordsEq]
    simp [versionLanes, Regs.get_set_ne, Value.writeView, Value.zext, Value.trunc,
      BitVec.and_assoc, masks]
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp [BitVec.getLsbD_and, BitVec.getLsbD_or]
    by_cases small : i < 32 <;> simp [small]
  rw [br, mergedPC, sh.2.1, wordsEq, mergedLive, mergedMem, sh.2.2.1]
  have zero : merged.flags.zf = (versionLanes s == 0#64) :=
    zf.trans (congrArg (· == 0#64) value)
  change merged.regs = _ at mergedRegs
  simp [Cc.eval, zero, BitVec.add_assoc, mergedRegs, sh.1, wordsEq, Regs.get_set_ne]

end Discv5.PacketDecode.X86_64
