import X86.Theorems
import Models.Discv5MsgFieldX86_64

namespace Discv5.Model.MsgField.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 16384
set_option maxHeartbeats 800000

private theorem check_sites : ∀ site : Fin 16,
    siteAt offsets[site.val]! = some site ∧ offsets[site.val]! < 2 ^ 64 ∧
      decode (siteBytes site) = some (instructionAt site) := by
  decide +kernel

theorem fetch_instruction {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (site : Fin 16) (here : s.rip = sitePC base site) :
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

abbrev retire (site : Fin 16) (s : Cpu) : Cpu := step (instructionAt site) s

private theorem and_full (x : Address) : x &&& 0xffffffffffffffff#64 = x :=
  BitVec.and_allOnes

local macro "simp_machine" h:ident : tactic => `(tactic|
  simp [step, Cpu.stopped, $h:term, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, Flags.logic, Flags.fromResult,
    Flags.addResult, Flags.subResult, and_full, Preserves, protectedState, keptRegs,
    mem, Ea.addr, Ea.offset, Scale.toVal, Cpu.readMem])

theorem site0 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 0 s) {s.regs with r8 := s.regs.rdi + 23776#64} (s.rip + 7) := by
  change Effect s (step ⟨.lea .q .r8 {base := some .rdi, disp := 23776}, 7⟩ s) _ _
  constructor <;> simp_machine live <;> rfl

theorem site1 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 1 s) {s.regs with r8 := s.regs.r8 + s.mem.readSize .q (s.regs.r8 + 8#64)} (s.rip + 4) := by
  change Effect s (step ⟨.bin .add .q (.reg .r8) (mem .r8 8), 4⟩ s) _ _
  constructor <;> simp_machine live <;> rfl

theorem site2 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 2 s) {s.regs with r9 := s.mem.readSize .q (s.regs.r8 + 24#64)} (s.rip + 4) := by
  change Effect s (step ⟨.mov .q (.reg .r9) (mem .r8 24), 4⟩ s) _ _
  constructor <;> simp_machine live <;> rfl

theorem site3 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 3 s) {s.regs with rcx := 1#64} (s.rip + 5) := by
  change Effect s (step ⟨.mov .d (.reg .rcx) (.imm 1), 5⟩ s) _ _
  constructor <;> simp_machine live <;> rfl

theorem site6 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 6 s) {s.regs with rax := s.regs.rcx} (s.rip + 3) := by
  change Effect s (step ⟨.mov .q (.reg .rax) (.reg .rcx), 3⟩ s) _ _
  constructor <;> simp_machine live <;> rfl

theorem site8 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 8 s) {s.regs with rax := s.regs.rax + s.regs.r8} (s.rip + 3) := by
  change Effect s (step ⟨.bin .add .q (.reg .rax) (.reg .r8), 3⟩ s) _ _
  constructor <;> simp_machine live <;> rfl

theorem site11 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 11 s) {s.regs with rsi := s.regs.rsi - 1#64} (s.rip + 3) := by
  change Effect s (step ⟨.un .dec .q (.reg .rsi), 3⟩ s) _ _
  constructor <;> simp_machine live <;> rfl

theorem site12 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 12 s) {s.regs with rcx := s.regs.rcx + s.mem.readSize .q (s.regs.rax + 24#64)} (s.rip + 4) := by
  change Effect s (step ⟨.bin .add .q (.reg .rcx) (mem .rax 24), 4⟩ s) _ _
  constructor <;> simp_machine live <;> rfl

theorem site14 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 14 s) {s.regs with rax := 0#64} (s.rip + 2) := by
  change Effect s (step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ s) _ _
  constructor <;> simp_machine live <;> rfl

theorem site4 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 4 s) s.regs (s.rip + 3) ∧
      (retire 4 s).flags.cf = s.regs.rcx.ult s.regs.r9 := by
  change Effect s (step ⟨.bin .cmp .q (.reg .rcx) (.reg .r9), 3⟩ s) _ _ ∧
    (step ⟨.bin .cmp .q (.reg .rcx) (.reg .r9), 3⟩ s).flags.cf = _
  constructor
  · constructor <;> simp_machine live <;> rfl
  · simp_machine live
    simp [Flags.sub, Flags.subCF, Flags.fromResult, Value.uval, Value.trunc, Size.mask, and_full, BitVec.ult]

theorem site7 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 7 s) {s.regs with rax := s.regs.rax <<< (5 : Nat)} (s.rip + 4) := by
  change Effect s (step ⟨.shift .shl .q (.reg .rax) (.imm8 5), 4⟩ s) _ _
  constructor <;> simp_machine live <;> simp [Flags.shiftCount] <;> rfl

theorem site9 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 9 s) s.regs (s.rip + 3) ∧ (retire 9 s).flags.zf = decide (s.regs.rsi = 0#64) := by
  change Effect s (step ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩ s) _ _ ∧
    (step ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩ s).flags.zf = _
  constructor
  · constructor <;> simp_machine live <;> rfl
  · simp_machine live
    simp [Value.isZero, Value.trunc, Size.mask, and_full]
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, decide_eq_true_eq])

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

private theorem preservesRip (s : Cpu) (address : Address) :
    Preserves s {s with rip := address} := rfl

theorem jump (s : Cpu) (live : s.ms = none)
    (valid : canonical (s.rip + 2#64 + (-29#64)) = true) :
    Effect s (retire 13 s) s.regs (s.rip + 2#64 + (-29#64)) := by
  change Effect s (step ⟨.jmp (.rel (-29#64)), 2⟩ s) _ _
  have checked : canonical (s.rip + BitVec.ofNat 64 2 + (-29#64)) = true := valid
  rw [step_jmp_rel (s := s) (len := 2) (-29#64) live checked]
  constructor
  · rfl
  · change (s.rip + BitVec.ofNat 64 2 + (-29#64)) =
      (s.rip + BitVec.ofNat 64 2 + (-29#64))
    rfl
  · exact preservesRip s (s.rip + BitVec.ofNat 64 2 + (-29#64))

end Discv5.Model.MsgField.X86_64
