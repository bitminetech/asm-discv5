import X86.Theorems
import Models.Discv5NodeRemoveX86_64

namespace Discv5.Model.NodeRemove.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 16384
set_option maxHeartbeats 800000

private theorem check_sites : ∀ site : Fin 31,
    siteAt offsets[site.val]! = some site ∧ offsets[site.val]! < 2 ^ 64 ∧
      decode (siteBytes site) = some (instructionAt site) := by
  decide +kernel

theorem fetch_instruction {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (site : Fin 31) (here : s.rip = sitePC base site) :
    fetch base s = some (instructionAt site) := by
  obtain ⟨found, inside, identified⟩ := check_sites site
  have relative : (s.rip - base).toNat = offsets[site.val]! := by
    rw [here, sitePC, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt inside]
  unfold fetch
  rw [relative, found]
  change decode (codeBytes s.mem s.rip (instructionAt site).len) = _
  rw [here, loaded site, identified]

theorem Preserves.live {s t : Cpu} (frame : Preserves s t) : t.ms = s.ms := by
  have same := congrArg Cpu.ms frame
  exact same

theorem Preserves.trans {a b c : Cpu} (head : Preserves a b) (tail : Preserves b c) :
    Preserves a c :=
  Eq.trans tail head

structure Effect (s t : Cpu) (regs : Regs) (ip : Address) : Prop where
  registers : t.regs = regs
  pc : t.rip = ip
  frame : Preserves s t
  memory : t.mem = s.mem

abbrev retire (site : Fin 31) (s : Cpu) : Cpu := step (instructionAt site) s

private theorem and_full (x : Address) : x &&& 0xffffffffffffffff#64 = x :=
  BitVec.and_allOnes

local macro "simp_machine" h:ident : tactic => `(tactic|
  simp [step, Cpu.stopped, $h:term, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, Flags.logic, Flags.fromResult,
    Flags.addResult, Flags.subResult, and_full, Preserves, protectedState, keptRegs,
    mem, Ea.addr, Ea.offset, Scale.toVal, Cpu.readMem, Cpu.writeMem])

private theorem trunc_byte (sz : Size) (small : 8 ≤ sz.bits) (byte : BitVec 8) :
    Value.trunc sz (byte.setWidth 64) = byte.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  change (Value.trunc sz (byte.setWidth 64)).getLsbD i = (byte.setWidth 64).getLsbD i
  rw [Value.trunc_getLsbD]
  by_cases inside : i < 8
  · rw [decide_eq_true (show i < sz.bits by omega), Bool.and_true]
  · simp [BitVec.getLsbD_of_ge byte i (by omega)]

private theorem read_byte (memory : Mem) (address : Address) :
    memory.readSize .b address = (memory.read address).setWidth 64 := by
  simp [Mem.readSize, Mem.readN, Size.bytes]

theorem site0 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 0 s) {s.regs with rax := (s.mem.read (s.regs.rsi + 104)).zeroExtend 64} (s.rip + 4) := by
  change Effect s (step ⟨.movx .zero .d .b .rax (mem .rsi 104), 4⟩ s) _ _
  constructor <;> simp_machine live <;> try rfl
  rw [read_byte, Value.zext, trunc_byte .b (by decide)]
  exact trunc_byte .d (by decide) _

theorem site1 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 1 s) {s.regs with rdx := (s.mem.read (s.regs.rsi + 105)).zeroExtend 64} (s.rip + 4) := by
  change Effect s (step ⟨.movx .zero .d .b .rdx (mem .rsi 105), 4⟩ s) _ _
  constructor <;> simp_machine live <;> try rfl
  rw [read_byte, Value.zext, trunc_byte .b (by decide)]
  exact trunc_byte .d (by decide) _

theorem site5 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 5 s) {s.regs with r8 := s.mem.readSize .q (s.regs.rdi + 8)} (s.rip + 4) := by
  change Effect s (step ⟨.mov .q (.reg .r8) (mem .rdi 8), 4⟩ s) _ _
  constructor <;> simp_machine live <;> try rfl

theorem site6 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 6 s) {s.regs with r8 := s.regs.r8 + 2096} (s.rip + 7) := by
  change Effect s (step ⟨.bin .add .q (.reg .r8) (.imm 2096), 7⟩ s) _ _
  constructor <;> simp_machine live <;> try rfl

theorem site7 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 7 s) {s.regs with r9 := 442} (s.rip + 6) := by
  change Effect s (step ⟨.mov .d (.reg .r9) (.imm 442), 6⟩ s) _ _
  constructor <;> simp_machine live <;> try rfl

theorem site8 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 8 s) {s.regs with r10 := 0} (s.rip + 3) := by
  change Effect s (step ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩ s) _ _
  constructor <;> simp_machine live <;> try rfl

theorem site11 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 11 s) {s.regs with rcx := (s.mem.read (s.regs.r8 + 105)).zeroExtend 64} (s.rip + 5) := by
  change Effect s (step ⟨.movx .zero .d .b .rcx (mem .r8 105), 5⟩ s) _ _
  constructor <;> simp_machine live <;> try rfl
  rw [read_byte, Value.zext, trunc_byte .b (by decide)]
  exact trunc_byte .d (by decide) _

theorem site16 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 16 s) {s.regs with rcx := s.mem.readSize .q (s.regs.r8 + 120)} (s.rip + 4) := by
  change Effect s (step ⟨.mov .q (.reg .rcx) (mem .r8 120), 4⟩ s) _ _
  constructor <;> simp_machine live <;> try rfl

theorem site19 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 19 s) {s.regs with r10 := s.regs.r8} (s.rip + 3) := by
  change Effect s (step ⟨.mov .q (.reg .r10) (.reg .r8), 3⟩ s) _ _
  constructor <;> simp_machine live <;> try rfl

theorem site20 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 20 s) {s.regs with r8 := s.regs.r8 + 448} (s.rip + 7) := by
  change Effect s (step ⟨.bin .add .q (.reg .r8) (.imm 448), 7⟩ s) _ _
  constructor <;> simp_machine live <;> try rfl

theorem site21 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 21 s) {s.regs with r9 := s.regs.r9 - 1} (s.rip + 3) := by
  change Effect s (step ⟨.un .dec .q (.reg .r9), 3⟩ s) _ _
  constructor <;> simp_machine live <;> try rfl

theorem site28 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 28 s) {s.regs with rax := s.mem.readSize .q (s.regs.rdi + 24)} (s.rip + 4) := by
  change Effect s (step ⟨.mov .q (.reg .rax) (mem .rdi 24), 4⟩ s) _ _
  constructor <;> simp_machine live <;> try rfl

theorem site14 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 14 s) s.regs (s.rip + 3) ∧
      (retire 14 s).flags.zf = decide (s.regs.r10 = 0#64) := by
  change Effect s (step ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩ s) _ _ ∧
    (step ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩ s).flags.zf = _
  constructor
  · constructor <;> simp_machine live <;> rfl
  · simp_machine live
    simp [Value.isZero, Value.trunc, Size.mask, and_full]
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, decide_eq_true_eq])

theorem site23 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 23 s) s.regs (s.rip + 3) ∧
      (retire 23 s).flags.zf = decide (s.regs.r10 = 0#64) := by
  change Effect s (step ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩ s) _ _ ∧
    (step ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩ s).flags.zf = _
  constructor
  · constructor <;> simp_machine live <;> rfl
  · simp_machine live
    simp [Value.isZero, Value.trunc, Size.mask, and_full]
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, decide_eq_true_eq])

theorem site17 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 17 s) s.regs (s.rip + 4) ∧
      (retire 17 s).flags.cf = s.regs.rcx.ult (s.mem.readSize .q (s.regs.r10 + 120)) := by
  change Effect s (step ⟨.bin .cmp .q (.reg .rcx) (mem .r10 120), 4⟩ s) _ _ ∧
    (step ⟨.bin .cmp .q (.reg .rcx) (mem .r10 120), 4⟩ s).flags.cf = _
  constructor
  · constructor <;> simp_machine live <;> rfl
  · simp_machine live
    simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval, Value.trunc, Size.mask, and_full, BitVec.ult]

theorem site21_zf (s : Cpu) (live : s.ms = none) :
    (retire 21 s).flags.zf = decide (s.regs.r9 = 1#64) := by
  change (step ⟨.un .dec .q (.reg .r9), 3⟩ s).flags.zf = _
  simp_machine live
  simp [Flags.dec, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask, and_full]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    have restored := congrArg (fun x => x + 1#64) h
    change s.regs.r9 - 1#64 + 1#64 = 0#64 + 1#64 at restored
    rwa [BitVec.sub_add_cancel, BitVec.zero_add] at restored
  · intro h
    simp [h]

theorem branch (s : Cpu) (c : Cc) (width : Nat) (delta target : Address)
    (live : s.ms = none) (destination : s.rip + BitVec.ofNat 64 width + delta = target)
    (valid : canonical target = true) :
    Effect s (step ⟨.jcc c delta, width⟩ s) s.regs
      (if c.eval s.flags then target else s.rip + BitVec.ofNat 64 width) := by
  rw [step_jcc c delta live (fun _ => destination.symm ▸ valid), destination]
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem return_effect (s : Cpu) (live : s.ms = none)
    (safe : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    Effect s (step ⟨.ret, 1⟩ s) {s.regs with rsp := s.regs.rsp + 8}
      (s.mem.readSize .q s.regs.rsp) := by
  rw [step_ret_taken live safe]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- The native store changes exactly the addressed little-endian value. -/
structure StoreEffect (s t : Cpu) (memory : Mem) (ip : Address) : Prop where
  registers : t.regs = s.regs
  pc : t.rip = ip
  frame : Preserves s t
  written : t.mem = memory

theorem site2 (s : Cpu) (live : s.ms = none) :
    StoreEffect s (retire 2 s) (s.mem.writeSize .b (s.regs.rsi + 104) 0) (s.rip + 4) := by
  change StoreEffect s (step ⟨.mov .b (mem .rsi 104) (.imm 0), 4⟩ s) _ _
  constructor <;> simp_machine live <;> rfl

theorem site25 (s : Cpu) (live : s.ms = none) :
    StoreEffect s (retire 25 s) (s.mem.writeSize .b (s.regs.r10 + 104) 1) (s.rip + 5) := by
  change StoreEffect s (step ⟨.mov .b (mem .r10 104) (.imm 1), 5⟩ s) _ _
  constructor <;> simp_machine live <;> rfl

theorem site26 (s : Cpu) (live : s.ms = none) :
    StoreEffect s (retire 26 s) (s.mem.writeSize .b (s.regs.r10 + 106) 0) (s.rip + 5) := by
  change StoreEffect s (step ⟨.mov .b (mem .r10 106) (.imm 0), 5⟩ s) _ _
  constructor <;> simp_machine live <;> rfl

theorem site27 (s : Cpu) (live : s.ms = none) :
    StoreEffect s (retire 27 s) (s.mem.writeSize .b (s.regs.r10 + 107) 0) (s.rip + 5) := by
  change StoreEffect s (step ⟨.mov .b (mem .r10 107) (.imm 0), 5⟩ s) _ _
  constructor <;> simp_machine live <;> rfl

theorem site29 (s : Cpu) (live : s.ms = none) :
    StoreEffect s (retire 29 s) (s.mem.writeSize .q (s.regs.r10 + 128) s.regs.rax) (s.rip + 7) := by
  change StoreEffect s (step ⟨.mov .q (mem .r10 128) (.reg .rax), 7⟩ s) _ _
  constructor <;> simp_machine live <;> rfl


private theorem truncate_setWidth {n : Nat} (size : Size) (width : size.bits = n)
    (v : Val) : Value.trunc size v = (v.setWidth n).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i inside
  simp only [Value.trunc_getLsbD, BitVec.getLsbD_setWidth, inside, decide_true, Bool.true_and, width]
  exact Bool.and_comm _ _

private theorem compare_zero (size : Size) (a b : Val) (f : Flags) :
    (Flags.sub size a b f).zf = decide (a.setWidth size.bits = b.setWidth size.bits) := by
  change (Value.isZero size (Flags.subResult size a b)) = _
  simp only [Value.isZero, Flags.subResult, Value.trunc_trunc]
  rw [truncate_setWidth size rfl]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  have bound : size.bits ≤ 64 := by cases size <;> decide
  have difference : (a - b).setWidth size.bits = a.setWidth size.bits - b.setWidth size.bits := by
    simp [BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ bound, BitVec.setWidth_neg_of_le bound]
  rw [difference]
  constructor
  · intro zero
    have numeric := congrArg BitVec.toNat zero
    have small := (a.setWidth size.bits - b.setWidth size.bits).isLt
    have clean : (a.setWidth size.bits - b.setWidth size.bits).toNat % 2^64 =
        (a.setWidth size.bits - b.setWidth size.bits).toNat :=
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) bound))
    simp only [BitVec.toNat_setWidth, clean] at numeric
    have zero' : a.setWidth size.bits - b.setWidth size.bits = 0#size.bits :=
      BitVec.eq_of_toNat_eq numeric
    have add := congrArg (· + b.setWidth size.bits) zero'
    simpa only [BitVec.sub_add_cancel, BitVec.zero_add] using add
  · intro same
    rw [same, BitVec.sub_self]
    cases size <;> rfl

theorem site3 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 3 s) s.regs (s.rip + 3) ∧
      (retire 3 s).flags.zf = decide (s.regs.rax.setWidth 32 = 1#32) := by
  change Effect s (step ⟨.bin .cmp .d (.reg .rax) (.imm 1), 3⟩ s) _ _ ∧
    (step ⟨.bin .cmp .d (.reg .rax) (.imm 1), 3⟩ s).flags.zf = _
  constructor
  · constructor <;> simp_machine live <;> rfl
  · rw [step_cmp_reg_imm .d .rax 1 live]
    change (Flags.sub .d (Value.trunc .d s.regs.rax) (Value.trunc .d 1) s.flags).zf = _
    rw [compare_zero, truncate_setWidth .d rfl]
    change decide (((s.regs.rax.setWidth 32).setWidth 64).setWidth 32 = 1#32) = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

theorem site9 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 9 s) s.regs (s.rip + 5) ∧
      (retire 9 s).flags.zf = decide (s.mem.read (s.regs.r8 + 104) = 2#8) := by
  change Effect s (step ⟨.bin .cmp .b (mem .r8 104) (.imm 2), 5⟩ s) _ _ ∧
    (step ⟨.bin .cmp .b (mem .r8 104) (.imm 2), 5⟩ s).flags.zf = _
  constructor
  · constructor <;> simp_machine live <;> rfl
  · unfold mem
    rw [step_cmp_mem_imm .b {base := some .r8, disp := 104} 2 live rfl]
    have ea : ({base := some .r8, disp := 104} : Ea).addr s (s.rip + 5#64) = s.regs.r8 + 104 := by
      simp [Ea.addr, Ea.offset, Regs.get]
    rw [ea]
    change (Flags.sub .b (s.mem.readSize .b (s.regs.r8 + 104)) (Value.trunc .b 2) s.flags).zf = _
    rw [compare_zero, read_byte]
    change decide (((s.mem.read (s.regs.r8 + 104)).setWidth 64).setWidth 8 = 2#8) = _
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 8 ≤ 64), BitVec.setWidth_eq]

theorem site12 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 12 s) s.regs (s.rip + 2) ∧
      (retire 12 s).flags.zf = decide (s.regs.rcx.setWidth 32 = s.regs.rdx.setWidth 32) := by
  change Effect s (step ⟨.bin .cmp .d (.reg .rcx) (.reg .rdx), 2⟩ s) _ _ ∧
    (step ⟨.bin .cmp .d (.reg .rcx) (.reg .rdx), 2⟩ s).flags.zf = _
  constructor
  · constructor <;> simp_machine live <;> rfl
  · rw [step_cmp_reg_reg .d .rcx .rdx live]
    change (Flags.sub .d (Value.trunc .d s.regs.rcx) (Value.trunc .d s.regs.rdx) s.flags).zf = _
    rw [compare_zero, truncate_setWidth .d rfl, truncate_setWidth .d rfl]
    simp [BitVec.setWidth_setWidth_of_le]

end Discv5.Model.NodeRemove.X86_64
