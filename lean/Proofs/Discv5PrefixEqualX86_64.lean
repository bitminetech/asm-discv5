import X86.Theorems
import Models.Discv5PrefixEqualX86_64Trace

namespace Discv5.Model.PrefixEqual.X86_64

open X86

set_option maxRecDepth 16384
set_option maxHeartbeats 1200000

private theorem check_sites : ∀ site : Fin 24,
    siteAt offsets[site.val]! = some site ∧ offsets[site.val]! < 2 ^ 64 ∧
      decode (siteBytes site) = some instructions[site.val]! := by
  decide +kernel

theorem fetch_instruction {base : Val} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (site : Fin 24) (here : s.rip = sitePC base site) :
    fetch base s = some (instructionAt site) := by
  obtain ⟨found, inside, identified⟩ := check_sites site
  have relative : (s.rip - base).toNat = offsets[site.val]! := by
    rw [here, sitePC, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt inside]
  unfold fetch
  rw [relative, found]
  change decode (codeBytes s.mem s.rip instructions[site.val]!.len) = _
  rw [here, sitePC, loaded site, identified]
  rfl

structure Effect (s next : Cpu) (regs : Regs) (pc : Val) : Prop where
  registers : next.regs = regs
  jump : next.rip = pc
  memory : next.mem = s.mem
  live : next.ms = none

theorem Effect.trans {s middle final : Cpu} {regs₁ regs₂ : Regs} {pc₁ pc₂ : Val}
    (head : Effect s middle regs₁ pc₁) (tail : Effect middle final regs₂ pc₂) :
    Effect s final regs₂ pc₂ :=
  ⟨tail.registers, tail.jump, tail.memory.trans head.memory, tail.live⟩

local macro "simp_machine" live:ident : tactic =>
  `(tactic| simp [step, Cpu.stopped, Op.lockIllegal, $live:term, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.readMem, Cpu.setFlags,
    Cpu.undefBit, Cpu.setRip, Cpu.setRipChecked, Regs.get, Regs.set,
    Ea.addr, Ea.offset, Value.writeView, Value.trunc, Value.zext, Mem.readSize, Mem.readN, Size.bytes,
    Flags.subResult, Flags.addResult, BitVec.add_assoc])

private theorem and_full (x : Val) : x &&& 0xffffffffffffffff#64 = x := by
  change x &&& BitVec.allOnes 64 = x
  exact BitVec.and_allOnes

private theorem retain_byte (sz : Size) (small : 8 ≤ sz.bits) (byte : BitVec 8) :
    byte.setWidth 64 &&& sz.mask = byte.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  change (Value.trunc sz (byte.setWidth 64)).getLsbD i = (byte.setWidth 64).getLsbD i
  rw [Value.trunc_getLsbD]
  by_cases inside : i < 8
  · rw [decide_eq_true (show i < sz.bits by omega), Bool.and_true]
  · simp [BitVec.getLsbD_of_ge byte i (by omega)]

private theorem trunc_d (x : Val) :
    x &&& Size.d.mask = (x.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (Value.trunc .d x).getLsbD i = _
  rw [Value.trunc_getLsbD]
  simp [Size.bits, hi, Bool.and_comm]
  rfl

theorem setup_effect (s : Cpu) (running : s.ms = none) :
    Effect s (retire 0 s) {s.regs with r9 := 0} (s.rip + 3) := by
  change Effect s (step ⟨.bin .xor .d (.reg .r9) (.reg .r9), 3⟩ s) _ _
  constructor <;> simp_machine running

theorem compare_effect (s : Cpu) (running : s.ms = none) :
    Effect s (retire 1 s) s.regs (s.rip + 4) ∧
      (retire 1 s).flags.cf = decide (s.regs.rdx.toNat < 8) := by
  change Effect s (step ⟨.bin .cmp .q (.reg .rdx) (.imm 8), 4⟩ s) _ _ ∧
    (step ⟨.bin .cmp .q (.reg .rdx) (.imm 8), 4⟩ s).flags.cf = _
  constructor
  · constructor <;> simp_machine running
  · simp_machine running
    simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval, Value.trunc, Size.mask, and_full]

theorem low_branch_effect (s : Cpu) (running : s.ms = none)
    (target : canonical (s.rip + 27#64) = true) :
    Effect s (retire 2 s) s.regs (if s.flags.cf then s.rip + 27 else s.rip + 2) := by
  change Effect s (step ⟨.jcc .b 25, 2⟩ s) _ _
  by_cases carry : s.flags.cf <;> constructor <;>
    simp [step, Cpu.stopped, running, Op.lockIllegal, Cc.eval, Cpu.setRip, Cpu.setRipChecked,
      target, carry, BitVec.add_assoc]

theorem left_load_effect (s : Cpu) (running : s.ms = none) :
    Effect s (retire 3 s)
      {s.regs with rax := (s.mem.read s.regs.rdi).setWidth 64} (s.rip + 3) := by
  change Effect s (step ⟨.movx .zero .d .b .rax (.mem { base := some .rdi }), 3⟩ s) _ _
  constructor <;> simp_machine running
  rw [retain_byte .b (by decide), retain_byte .d (by decide)]

theorem right_load_effect (s : Cpu) (running : s.ms = none) :
    Effect s (retire 4 s)
      {s.regs with r8 := (s.mem.read s.regs.rsi).setWidth 64} (s.rip + 4) := by
  change Effect s (step ⟨.movx .zero .d .b .r8 (.mem { base := some .rsi }), 4⟩ s) _ _
  constructor <;> simp_machine running
  rw [retain_byte .b (by decide), retain_byte .d (by decide)]

theorem xor_effect (s : Cpu) (running : s.ms = none) :
    Effect s (retire 5 s)
      {s.regs with rax := ((s.regs.rax ^^^ s.regs.r8).setWidth 32).setWidth 64} (s.rip + 3) := by
  change Effect s (step ⟨.bin .xor .d (.reg .rax) (.reg .r8), 3⟩ s) _ _
  constructor <;> simp_machine running
  simp only [trunc_d, ← BitVec.setWidth_xor,
    BitVec.setWidth_setWidth (by decide : ¬ (64 < 32 ∧ 64 < 32)), BitVec.setWidth_eq]

theorem or_effect (s : Cpu) (running : s.ms = none) :
    Effect s (retire 6 s)
      {s.regs with r9 := ((s.regs.r9 ||| s.regs.rax).setWidth 32).setWidth 64} (s.rip + 3) := by
  change Effect s (step ⟨.bin .or .d (.reg .r9) (.reg .rax), 3⟩ s) _ _
  constructor <;> simp_machine running
  simp only [trunc_d, ← BitVec.setWidth_or,
    BitVec.setWidth_setWidth (by decide : ¬ (64 < 32 ∧ 64 < 32)), BitVec.setWidth_eq]

theorem advance_effect (s : Cpu) (running : s.ms = none) :
    Effect s (executeSites [7, 8, 9] s)
      {s.regs with rdi := s.regs.rdi + 1, rsi := s.regs.rsi + 1, rdx := s.regs.rdx - 8}
      (s.rip + 10) := by
  change Effect s (step ⟨.bin .sub .q (.reg .rdx) (.imm 8), 4⟩
    (step ⟨.un .inc .q (.reg .rsi), 3⟩ (step ⟨.un .inc .q (.reg .rdi), 3⟩ s))) _ _
  constructor <;> simp_machine running
  simp [Size.mask, and_full]

theorem jump_effect (s : Cpu) (running : s.ms = none)
    (target : canonical (s.rip - 29#64) = true) :
    Effect s (retire 10 s) s.regs (s.rip - 29#64) := by
  have addr : s.rip + BitVec.ofNat 64 2 + (-31#64) = s.rip - 29#64 := by
    rw [BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  change Effect s (step ⟨.jmp (.rel (-31#64)), 2⟩ s) _ _
  rw [step_jmp_rel (-31#64) running (addr.symm ▸ target), addr]
  exact ⟨rfl, rfl, rfl, running⟩

theorem test_count_effect (s : Cpu) (running : s.ms = none) :
    Effect s (retire 11 s) s.regs (s.rip + 3) ∧
      (retire 11 s).flags.zf = decide (s.regs.rdx = 0#64) := by
  change Effect s (step ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩ s) _ _ ∧ _
  constructor
  · constructor <;> simp_machine running
  · change (step ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩ s).flags.zf = _
    simp_machine running
    simp [Flags.logic, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, and_full]
    exact Bool.eq_iff_iff.mpr (by simp)

theorem zero_branch_effect (s : Cpu) (running : s.ms = none)
    (target : canonical (s.rip + 24#64) = true) :
    Effect s (retire 12 s) s.regs (if s.flags.zf then s.rip + 24 else s.rip + 2) := by
  change Effect s (step ⟨.jcc .e 22, 2⟩ s) _ _
  by_cases zero : s.flags.zf <;> constructor <;>
    simp [step, Cpu.stopped, running, Op.lockIllegal, Cc.eval, Cpu.setRip, Cpu.setRipChecked,
      target, zero, BitVec.add_assoc]

theorem shift_count_effect (s : Cpu) (running : s.ms = none) :
    Effect s (executeSites [16, 17] s)
      {s.regs with rcx := ((8#64 - s.regs.rdx).setWidth 32).setWidth 64} (s.rip + 7) := by
  change Effect s (step ⟨.bin .sub .d (.reg .rcx) (.reg .rdx), 2⟩
    (step ⟨.mov .d (.reg .rcx) (.imm 8), 5⟩ s)) _ _
  constructor <;> simp_machine running
  simp only [trunc_d, show (8#64).setWidth 32 = 8#32 from rfl,
    BitVec.setWidth_setWidth (by decide : ¬ (64 < 32 ∧ 64 < 32)), BitVec.setWidth_eq]
  simp only [BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ (by decide : 32 ≤ 64),
    BitVec.setWidth_neg_of_le (by decide : 32 ≤ 64),
    BitVec.setWidth_setWidth (by decide : ¬ (64 < 32 ∧ 64 < 32)),
    BitVec.setWidth_eq]
  rfl

theorem shift_effect (s : Cpu) (running : s.ms = none) :
    let amount := s.regs.rcx.toNat % 32
    Effect s (retire 18 s)
      {s.regs with rax := ((s.regs.rax.setWidth 32 >>> amount).setWidth 64)} (s.rip + 2) := by
  have count : Flags.shiftCount .d (s.regs.rcx.setWidth 8 &&& Size.b.mask.setWidth 8) =
      s.regs.rcx.toNat % 32 := by
    change Flags.shiftCount .d (s.regs.rcx.setWidth 8 &&& BitVec.allOnes 8) = _
    simp [Flags.shiftCount]
    rw [show 255 = 2^8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  change Effect s (step ⟨.shift .shr .d (.reg .rax) .cl, 2⟩ s) _ _
  by_cases zero : s.regs.rcx.toNat % 32 = 0
  <;> constructor
  <;> simp [step, Cpu.stopped, running, Op.lockIllegal, count,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.undefBit,
    Cpu.setRip, Regs.get, Regs.set, Value.trunc, Value.writeView, zero, trunc_d]
  all_goals simp only [← BitVec.setWidth_ushiftRight (by decide : 32 ≤ 64),
    BitVec.setWidth_setWidth (by decide : ¬ (64 < 32 ∧ 64 < 32)), BitVec.setWidth_eq]

theorem finish_effect (s : Cpu) (running : s.ms = none)
    (target : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    Effect s (executeSites finishSites s)
      {s.regs with rax := if s.regs.r9.setWidth 32 = 0#32 then 1 else 0, rsp := s.regs.rsp + 8}
      (s.mem.readSize .q s.regs.rsp) := by
  change Effect s (step ⟨.ret, 1⟩ (step ⟨.setcc .e (.reg .rax), 3⟩
    (step ⟨.bin .test .d (.reg .r9) (.reg .r9), 3⟩
      (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s)))) _ _
  have isZero : Value.isZero .d (s.regs.r9 &&& Size.d.mask) =
      decide (s.regs.r9.setWidth 32 = 0#32) := by
    simp only [Value.isZero, Value.trunc, trunc_d, BitVec.setWidth_eq,
      BitVec.setWidth_setWidth (by decide : ¬ (64 < 32 ∧ 64 < 32))]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have t := congrArg (BitVec.setWidth 32) h
      simpa [BitVec.setWidth_setWidth (by decide : ¬ (64 < 32 ∧ 64 < 32))] using t
    · intro h
      simp [h]
  by_cases zero : s.regs.r9.setWidth 32 = 0#32
  <;> constructor
  <;> simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.readMem, Cpu.setFlags,
    Cpu.undefBit, Cpu.setRip, Regs.get, Regs.set, Cc.eval,
    Flags.logic, Flags.fromResult, Value.writeView, Value.trunc, target, zero]
  all_goals simp only [BitVec.and_assoc, BitVec.and_self, isZero, zero, decide_true, decide_false,
    if_true, Bool.false_eq_true, if_false] <;> rfl

end Discv5.Model.PrefixEqual.X86_64
