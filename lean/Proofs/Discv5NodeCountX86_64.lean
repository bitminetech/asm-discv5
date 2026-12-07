import X86.Theorems
import Models.Discv5NodeCountX86_64

namespace Discv5.Model.NodeCount.X86_64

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

theorem Preserves.memory {s t : Cpu} (frame : Preserves s t) : t.mem = s.mem := by
  have same := congrArg Cpu.mem frame
  exact same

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

abbrev retire (site : Fin 31) (s : Cpu) : Cpu := step (instructionAt site) s

private theorem and_full (x : Address) : x &&& 0xffffffffffffffff#64 = x :=
  BitVec.and_allOnes

local macro "simp_machine" h:ident : tactic => `(tactic|
  simp [step, Cpu.stopped, $h:term, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, Flags.logic, Flags.fromResult,
    Flags.addResult, Flags.subResult, and_full, Preserves, protectedState, keptRegs,
    mem, Ea.addr, Ea.offset, Scale.toVal, Cpu.readMem])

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
    Effect s (retire 0 s) {s.regs with r8 := s.mem.readSize .q (s.regs.rdi + 8)} (s.rip + 4) := by
  change Effect s (step ⟨.mov .q (.reg .r8) (mem .rdi 8), 4⟩ s) _ _
  constructor <;> simp_machine live <;> try rfl

theorem site1 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 1 s) {s.regs with r8 := s.regs.r8 + 2096} (s.rip + 7) := by
  change Effect s (step ⟨.bin .add .q (.reg .r8) (.imm 2096), 7⟩ s) _ _
  constructor <;> simp_machine live <;> try rfl

theorem site2 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 2 s) {s.regs with r9 := 442} (s.rip + 6) := by
  change Effect s (step ⟨.mov .d (.reg .r9) (.imm 442), 6⟩ s) _ _
  constructor <;> simp_machine live <;> try rfl

theorem site3 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 3 s) {s.regs with rax := 0} (s.rip + 2) := by
  change Effect s (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s) _ _
  constructor <;> simp_machine live <;> try rfl

theorem site4 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 4 s) {s.regs with r10 := 0} (s.rip + 3) := by
  change Effect s (step ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩ s) _ _
  constructor <;> simp_machine live <;> try rfl

theorem site5 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 5 s) {s.regs with r11 := 0} (s.rip + 3) := by
  change Effect s (step ⟨.bin .xor .d (.reg .r11) (.reg .r11), 3⟩ s) _ _
  constructor <;> simp_machine live <;> try rfl

theorem site6 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 6 s) {s.regs with rcx := (s.mem.read (s.regs.r8 + 104)).zeroExtend 64} (s.rip + 5) := by
  change Effect s (step ⟨.movx .zero .d .b .rcx (mem .r8 104), 5⟩ s) _ _
  constructor <;> simp_machine live <;> try rfl
  rw [read_byte, Value.zext, trunc_byte .b (by decide)]
  exact trunc_byte .d (by decide) _

theorem site11 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 11 s) {s.regs with r10 := s.regs.r8} (s.rip + 3) := by
  change Effect s (step ⟨.mov .q (.reg .r10) (.reg .r8), 3⟩ s) _ _
  constructor <;> simp_machine live <;> try rfl

theorem site15 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 15 s) {s.regs with rcx := (s.mem.read (s.regs.r8 + 105)).zeroExtend 64} (s.rip + 5) := by
  change Effect s (step ⟨.movx .zero .d .b .rcx (mem .r8 105), 5⟩ s) _ _
  constructor <;> simp_machine live <;> try rfl
  rw [read_byte, Value.zext, trunc_byte .b (by decide)]
  exact trunc_byte .d (by decide) _

theorem site18 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 18 s) {s.regs with rax := s.regs.rax + 1} (s.rip + 3) := by
  change Effect s (step ⟨.un .inc .q (.reg .rax), 3⟩ s) _ _
  constructor <;> simp_machine live <;> try rfl

theorem site21 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 21 s) {s.regs with rcx := s.mem.readSize .q (s.regs.r8 + 120)} (s.rip + 4) := by
  change Effect s (step ⟨.mov .q (.reg .rcx) (mem .r8 120), 4⟩ s) _ _
  constructor <;> simp_machine live <;> try rfl

theorem site24 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 24 s) {s.regs with r11 := s.regs.r8} (s.rip + 3) := by
  change Effect s (step ⟨.mov .q (.reg .r11) (.reg .r8), 3⟩ s) _ _
  constructor <;> simp_machine live <;> try rfl

theorem site25 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 25 s) {s.regs with r8 := s.regs.r8 + 448} (s.rip + 7) := by
  change Effect s (step ⟨.bin .add .q (.reg .r8) (.imm 448), 7⟩ s) _ _
  constructor <;> simp_machine live <;> try rfl

theorem site26 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 26 s) {s.regs with r9 := s.regs.r9 - 1} (s.rip + 3) := by
  change Effect s (step ⟨.un .dec .q (.reg .r9), 3⟩ s) _ _
  constructor <;> simp_machine live <;> try rfl

theorem site28 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 28 s) {s.regs with rdx := s.regs.r10} (s.rip + 3) := by
  change Effect s (step ⟨.mov .q (.reg .rdx) (.reg .r10), 3⟩ s) _ _
  constructor <;> simp_machine live <;> try rfl

theorem site29 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 29 s) {s.regs with rcx := s.regs.r11} (s.rip + 3) := by
  change Effect s (step ⟨.mov .q (.reg .rcx) (.reg .r11), 3⟩ s) _ _
  constructor <;> simp_machine live <;> try rfl

theorem site7 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 7 s) s.regs (s.rip + 2) ∧
      (retire 7 s).flags.zf = decide (s.regs.rcx.truncate 32 = 0#32) := by
  change Effect s (step ⟨.bin .test .d (.reg .rcx) (.reg .rcx), 2⟩ s) _ _ ∧
    (step ⟨.bin .test .d (.reg .rcx) (.reg .rcx), 2⟩ s).flags.zf = _
  constructor
  · constructor <;> simp_machine live <;> rfl
  · simp_machine live
    simp [Value.isZero, Value.trunc, Size.mask]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    have mask (v : Nat) : v &&& 4294967295 = v % 2 ^ 32 :=
      Nat.and_two_pow_sub_one_eq_mod v 32
    constructor
    · intro h
      apply BitVec.eq_of_toNat_eq
      have masked := congrArg BitVec.toNat h
      change s.regs.rcx.toNat &&& 4294967295 &&& 4294967295 &&& 4294967295 = 0 at masked
      change s.regs.rcx.toNat % 2 ^ 32 = 0
      simpa only [mask, Nat.mod_mod] using masked
    · intro h
      apply BitVec.eq_of_toNat_eq
      have clipped := congrArg BitVec.toNat h
      change s.regs.rcx.toNat % 2 ^ 32 = 0 at clipped
      change s.regs.rcx.toNat &&& 4294967295 &&& 4294967295 &&& 4294967295 = 0
      simpa only [mask, Nat.mod_mod] using clipped

theorem site9 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 9 s) s.regs (s.rip + 3) ∧
      (retire 9 s).flags.zf = decide (s.regs.r10 = 0#64) := by
  change Effect s (step ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩ s) _ _ ∧
    (step ⟨.bin .test .q (.reg .r10) (.reg .r10), 3⟩ s).flags.zf = _
  constructor
  · constructor <;> simp_machine live <;> rfl
  · simp_machine live
    simp [Value.isZero, Value.trunc, Size.mask, and_full]
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, decide_eq_true_eq])

theorem site19 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 19 s) s.regs (s.rip + 3) ∧
      (retire 19 s).flags.zf = decide (s.regs.r11 = 0#64) := by
  change Effect s (step ⟨.bin .test .q (.reg .r11) (.reg .r11), 3⟩ s) _ _ ∧
    (step ⟨.bin .test .q (.reg .r11) (.reg .r11), 3⟩ s).flags.zf = _
  constructor
  · constructor <;> simp_machine live <;> rfl
  · simp_machine live
    simp [Value.isZero, Value.trunc, Size.mask, and_full]
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, decide_eq_true_eq])

theorem site13 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 13 s) s.regs (s.rip + 3) ∧
      (retire 13 s).flags.zf = decide (s.regs.rcx = s.regs.rdx) := by
  change Effect s (step ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩ s) _ _ ∧
    (step ⟨.bin .cmp .q (.reg .rcx) (.reg .rdx), 3⟩ s).flags.zf = _
  refine ⟨by constructor <;> simp_machine live <;> rfl, ?_⟩
  · simp_machine live
    simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask, and_full]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have restored := congrArg (fun x => x + s.regs.rdx) h
      change s.regs.rcx - s.regs.rdx + s.regs.rdx = 0#64 + s.regs.rdx at restored
      rwa [BitVec.sub_add_cancel, BitVec.zero_add] at restored
    · intro h
      simp [h]

theorem site16 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 16 s) s.regs (s.rip + 3) ∧
      (retire 16 s).flags.zf = decide (s.regs.rcx = s.regs.rsi) := by
  change Effect s (step ⟨.bin .cmp .q (.reg .rcx) (.reg .rsi), 3⟩ s) _ _ ∧
    (step ⟨.bin .cmp .q (.reg .rcx) (.reg .rsi), 3⟩ s).flags.zf = _
  refine ⟨by constructor <;> simp_machine live <;> rfl, ?_⟩
  · simp_machine live
    simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask, and_full]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have restored := congrArg (fun x => x + s.regs.rsi) h
      change s.regs.rcx - s.regs.rsi + s.regs.rsi = 0#64 + s.regs.rsi at restored
      rwa [BitVec.sub_add_cancel, BitVec.zero_add] at restored
    · intro h
      simp [h]

theorem site22 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 22 s) s.regs (s.rip + 4) ∧
      (retire 22 s).flags.cf = s.regs.rcx.ult (s.mem.readSize .q (s.regs.r11 + 120)) := by
  change Effect s (step ⟨.bin .cmp .q (.reg .rcx) (mem .r11 120), 4⟩ s) _ _ ∧
    (step ⟨.bin .cmp .q (.reg .rcx) (mem .r11 120), 4⟩ s).flags.cf = _
  constructor
  · constructor <;> simp_machine live <;> rfl
  · simp_machine live
    simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval, Value.trunc, Size.mask, and_full, BitVec.ult]

theorem site26_zf (s : Cpu) (live : s.ms = none) :
    (retire 26 s).flags.zf = decide (s.regs.r9 = 1#64) := by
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
  exact ⟨rfl, rfl, rfl⟩

theorem return_effect (s : Cpu) (live : s.ms = none)
    (safe : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    Effect s (step ⟨.ret, 1⟩ s) {s.regs with rsp := s.regs.rsp + 8}
      (s.mem.readSize .q s.regs.rsp) := by
  rw [step_ret_taken live safe]
  exact ⟨rfl, rfl, rfl⟩

theorem jump (s : Cpu) (live : s.ms = none) (valid : canonical (s.rip + 2#64 + 36#64) = true) :
    Effect s (retire 12 s) s.regs (s.rip + 2#64 + 36#64) := by
  change Effect s (step ⟨.jmp (.rel 36), 2⟩ s) _ _
  rw [step_jmp_rel 36 live valid]
  exact ⟨rfl, rfl, rfl⟩

end Discv5.Model.NodeCount.X86_64
