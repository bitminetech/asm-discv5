import X86.Theorems
import Models.Discv5CloserX86_64Trace

namespace Discv5.Model.Closer.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 16384
set_option maxHeartbeats 800000

private theorem check_sites : ∀ site : Fin 18,
    siteAt offsets[site.val]! = some site ∧ offsets[site.val]! < 2 ^ 64 ∧
      decode (siteBytes site) = some (instructionAt site) := by
  decide +kernel

theorem fetch_instruction {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (site : Fin 18) (here : s.rip = sitePC base site) :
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

abbrev retire (site : Fin 18) (s : Cpu) : Cpu := step (instructionAt site) s

private theorem and_full (x : Address) : x &&& 0xffffffffffffffff#64 = x :=
  BitVec.and_allOnes

local macro "simp_machine" h:ident : tactic => `(tactic|
  simp [step, Cpu.stopped, $h:term, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, Flags.logic, Flags.fromResult,
    Flags.addResult, Flags.subResult, and_full, Preserves, protectedState, keptRegs])

theorem setup (s : Cpu) (live : s.ms = none) :
    Effect s (retire 0 s) {s.regs with rcx := 0} (s.rip + 2) := by
  change Effect s (step ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ s) _ _
  constructor <;> simp_machine live

theorem loadA (s : Cpu) (live : s.ms = none) :
    Effect s (retire 1 s) {s.regs with rax := s.mem.readSize .q (s.regs.rdi + s.regs.rcx)}
      (s.rip + 4) := by
  change Effect s (step ⟨.mov .q (.reg .rax) (indexed .rdi), 4⟩ s) _ _
  constructor <;> simp_machine live
  all_goals simp [indexed, Ea.addr, Ea.offset, Scale.toVal, Regs.get, Cpu.readMem]

theorem loadB (s : Cpu) (live : s.ms = none) :
    Effect s (retire 2 s) {s.regs with r8 := s.mem.readSize .q (s.regs.rsi + s.regs.rcx)}
      (s.rip + 4) := by
  change Effect s (step ⟨.mov .q (.reg .r8) (indexed .rsi), 4⟩ s) _ _
  constructor <;> simp_machine live
  all_goals simp [indexed, Ea.addr, Ea.offset, Scale.toVal, Regs.get, Cpu.readMem]

theorem loadTarget (s : Cpu) (live : s.ms = none) :
    Effect s (retire 3 s) {s.regs with r9 := s.mem.readSize .q (s.regs.rdx + s.regs.rcx)}
      (s.rip + 4) := by
  change Effect s (step ⟨.mov .q (.reg .r9) (indexed .rdx), 4⟩ s) _ _
  constructor <;> simp_machine live
  all_goals simp [indexed, Ea.addr, Ea.offset, Scale.toVal, Regs.get, Cpu.readMem]

theorem xorA (s : Cpu) (live : s.ms = none) :
    Effect s (retire 4 s) {s.regs with rax := s.regs.rax ^^^ s.regs.r9} (s.rip + 3) := by
  change Effect s (step ⟨.bin .xor .q (.reg .rax) (.reg .r9), 3⟩ s) _ _
  constructor <;> simp_machine live

theorem xorB (s : Cpu) (live : s.ms = none) :
    Effect s (retire 5 s) {s.regs with r8 := s.regs.r8 ^^^ s.regs.r9} (s.rip + 3) := by
  change Effect s (step ⟨.bin .xor .q (.reg .r8) (.reg .r9), 3⟩ s) _ _
  constructor <;> simp_machine live

theorem swapA (s : Cpu) (live : s.ms = none) :
    Effect s (retire 6 s) {s.regs with rax := Value.bswap .q s.regs.rax} (s.rip + 3) := by
  change Effect s (step ⟨.bswap .q .rax, 3⟩ s) _ _
  constructor <;> simp_machine live

theorem swapB (s : Cpu) (live : s.ms = none) :
    Effect s (retire 7 s) {s.regs with r8 := Value.bswap .q s.regs.r8} (s.rip + 3) := by
  change Effect s (step ⟨.bswap .q .r8, 3⟩ s) _ _
  constructor <;> simp_machine live

theorem cmp (s : Cpu) (live : s.ms = none) :
    Effect s (retire 8 s) s.regs (s.rip + 3) ∧
      (retire 8 s).flags.zf = decide (s.regs.rax = s.regs.r8) ∧
      (retire 8 s).flags.cf = s.regs.rax.ult s.regs.r8 := by
  change Effect s (step ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩ s) _ _ ∧
    (step ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩ s).flags.zf = _ ∧
    (step ⟨.bin .cmp .q (.reg .rax) (.reg .r8), 3⟩ s).flags.cf = _
  refine ⟨by constructor <;> simp_machine live <;> rfl, ?_, ?_⟩
  · simp_machine live
    simp [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, Size.mask, and_full]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h
      have restored := congrArg (fun x => x + s.regs.r8) h
      change s.regs.rax - s.regs.r8 + s.regs.r8 = 0#64 + s.regs.r8 at restored
      rwa [BitVec.sub_add_cancel, BitVec.zero_add] at restored
    · intro h
      simp [h]
  · simp_machine live
    simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval, Value.trunc, Size.mask, and_full, BitVec.ult]

theorem branch (s : Cpu) (c : Cc) (width : Nat) (delta target : Address)
    (live : s.ms = none) (destination : s.rip + BitVec.ofNat 64 width + delta = target)
    (valid : canonical target = true) :
    Effect s (step ⟨.jcc c delta, width⟩ s) s.regs
      (if c.eval s.flags then target else s.rip + BitVec.ofNat 64 width) := by
  rw [step_jcc c delta live (fun _ => destination.symm ▸ valid), destination]
  exact ⟨rfl, rfl, rfl⟩

theorem add_index (s : Cpu) (live : s.ms = none) :
    Effect s (retire 10 s) {s.regs with rcx := s.regs.rcx + 8} (s.rip + 4) := by
  change Effect s (step ⟨.bin .add .q (.reg .rcx) (.imm 8), 4⟩ s) _ _
  constructor <;> simp_machine live <;> rfl

theorem cmp_index (s : Cpu) (live : s.ms = none) :
    Effect s (retire 11 s) s.regs (s.rip + 4) ∧
      (retire 11 s).flags.cf = decide (s.regs.rcx.toNat < 32) := by
  change Effect s (step ⟨.bin .cmp .q (.reg .rcx) (.imm 32), 4⟩ s) _ _ ∧
    (step ⟨.bin .cmp .q (.reg .rcx) (.imm 32), 4⟩ s).flags.cf = _
  constructor
  · constructor <;> simp_machine live <;> rfl
  · simp_machine live
    simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval, Value.trunc, Size.mask, and_full]

theorem zero (s : Cpu) (live : s.ms = none) :
    Effect s (retire 13 s) {s.regs with rax := 0} (s.rip + 2) := by
  change Effect s (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s) _ _
  constructor <;> simp_machine live

theorem set_below (s : Cpu) (live : s.ms = none) :
    Effect s (retire 15 s) {s.regs with rax := Value.writeView .b s.regs.rax (if s.flags.cf then 1 else 0)} (s.rip + 3) := by
  change Effect s (step ⟨.setcc .b (.reg .rax), 3⟩ s) _ _
  cases h : s.flags.cf <;> constructor <;> simp_machine live <;> simp [Cc.eval, h]

theorem extract_below (s : Cpu) (live : s.ms = none) :
    Effect s (retire 16 s) {s.regs with rax := (s.regs.rax.setWidth 8).setWidth 64}
      (s.rip + 3) := by
  change Effect s (step ⟨.movx .zero .d .b .rax (.reg .rax), 3⟩ s) _ _
  constructor <;> simp_machine live
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change (Value.trunc .d (Value.trunc .b (Value.trunc .b s.regs.rax))).getLsbD i = _
  rw [Value.trunc_getLsbD, Value.trunc_getLsbD, Value.trunc_getLsbD]
  by_cases within : i < 8
  · have word : i < 32 := by omega
    simp [Size.bits, hi, within, word]
  · simp [Size.bits, within]

theorem return_effect (s : Cpu) (live : s.ms = none)
    (safe : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    Effect s (step ⟨.ret, 1⟩ s) {s.regs with rsp := s.regs.rsp + 8}
      (s.mem.readSize .q s.regs.rsp) := by
  rw [step_ret_taken live safe]
  exact ⟨rfl, rfl, rfl⟩

private theorem byte_piece (v : Val) (i k : Nat) (inWord : i < 64) (piece : k < 8) :
    ((((v >>> (8 * k)) &&& (255 : Val)) <<< (8 * (7 - k)))).getLsbD i =
      if i / 8 = 7 - k then v.getLsbD (8 * k + i % 8) else false := by
  have mask (j : Nat) : (255 : Val).getLsbD j = decide (j < 8) := by
    change (2^8 - 1 : Nat).testBit j = _
    exact Nat.testBit_two_pow_sub_one 8 j
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, mask]
  by_cases selected : i / 8 = 7 - k
  · have after : ¬ i < 8 * (7 - k) := by omega
    have lane : i - 8 * (7 - k) = i % 8 := by omega
    simp [selected, after, inWord, lane, Nat.mod_lt _ (by decide : 0 < 8)]
  · by_cases before : i < 8 * (7 - k)
    · simp [before, selected]
    · have after : ¬ i - 8 * (7 - k) < 8 := by omega
      simp [before, selected, after]

private theorem swap_bit (v : Val) (i : Nat) (hi : i < 64) :
    (Value.bswap .q v).getLsbD i = v.getLsbD (8 * (7 - i / 8) + i % 8) := by
  change (Value.byteRev 8 (v &&& BitVec.allOnes 64)).getLsbD i = _
  rw [BitVec.and_allOnes]
  have zero : (0 : Val).getLsbD i = false := by simp [BitVec.getLsbD]
  simp only [Value.byteRev, show List.range 8 = [0,1,2,3,4,5,6,7] by decide +kernel,
    List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or, zero]
  have term (k : Nat) (hk : k < 8) :
      (((v >>> (8 * k)) &&& (255 : Val)) <<< (8 * (8 - 1 - k))).getLsbD i =
        if i / 8 = 7 - k then v.getLsbD (8 * k + i % 8) else false := byte_piece v i k hi hk
  simp only [term 0 (by decide), term 1 (by decide), term 2 (by decide), term 3 (by decide),
    term 4 (by decide), term 5 (by decide), term 6 (by decide), term 7 (by decide)]
  have window : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨ i / 8 = 4 ∨
      i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
  rcases window with h | h | h | h | h | h | h | h <;> simp [h]

theorem bswap_xor (a b : Address) : Value.bswap .q (a ^^^ b) = Value.bswap .q a ^^^ Value.bswap .q b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [swap_bit _ _ hi, BitVec.getLsbD_xor, BitVec.getLsbD_xor,
    swap_bit _ _ hi, swap_bit _ _ hi]

theorem branch_flags (s : Cpu) (c : Cc) (width : Nat) (delta target : Address)
    (live : s.ms = none) (destination : s.rip + BitVec.ofNat 64 width + delta = target)
    (valid : canonical target = true) :
    (step ⟨.jcc c delta, width⟩ s).flags = s.flags := by
  rw [step_jcc c delta live (fun _ => destination.symm ▸ valid)]

end Discv5.Model.Closer.X86_64
