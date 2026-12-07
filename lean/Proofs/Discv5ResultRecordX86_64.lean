import X86.Theorems
import Models.Discv5ResultRecordX86_64

namespace Discv5.Model.ResultRecord.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 16384
set_option maxHeartbeats 800000

private theorem check_sites : ∀ site : Fin 9,
    siteAt offsets[site.val]! = some site ∧ offsets[site.val]! < 2 ^ 64 ∧
      decode (siteBytes site) = some (instructionAt site) := by
  decide +kernel

theorem fetch_instruction {base : Address} {s : Cpu} (loaded : ImageLoaded base s.mem)
    (site : Fin 9) (here : s.rip = sitePC base site) :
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

abbrev retire (site : Fin 9) (s : Cpu) : Cpu := step (instructionAt site) s

private theorem and_full (x : Address) : x &&& 0xffffffffffffffff#64 = x :=
  BitVec.and_allOnes

local macro "simp_machine" h:ident : tactic => `(tactic|
  simp [step, Cpu.stopped, $h:term, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, Flags.logic, Flags.fromResult,
    Flags.addResult, Flags.subResult, and_full, Preserves, protectedState, keptRegs,
    mem, Ea.addr, Ea.offset, Scale.toVal, Cpu.readMem])

theorem site0 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 0 s) s.regs (s.rip + 3) ∧ (retire 0 s).flags.zf = decide (s.regs.rsi = 0#64) := by
  change Effect s (step ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩ s) _ _ ∧
    (step ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩ s).flags.zf = _
  constructor
  · constructor <;> simp_machine live <;> rfl
  · simp_machine live
    simp [Value.isZero, Value.trunc, Size.mask, and_full]
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, decide_eq_true_eq])

theorem site2 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 2 s) {s.regs with rcx := s.mem.readSize .q (s.regs.rdi + 8#64)} (s.rip + 4) := by
  change Effect s (step ⟨.mov .q (.reg .rcx) (mem .rdi 8), 4⟩ s) _ _
  constructor <;> simp_machine live <;> rfl

theorem site3 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 3 s) {s.regs with rdx := s.mem.readSize .q (s.regs.rcx + 184#64)} (s.rip + 7) := by
  change Effect s (step ⟨.mov .q (.reg .rdx) (mem .rcx 184), 7⟩ s) _ _
  constructor <;> simp_machine live <;> rfl

theorem site4 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 4 s) {s.regs with rax := s.regs.rcx + 192#64} (s.rip + 7) := by
  change Effect s (step ⟨.lea .q .rax {base := some .rcx, disp := 192}, 7⟩ s) _ _
  constructor <;> simp_machine live <;> rfl

theorem site6 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 6 s) {s.regs with rax := s.regs.rsi + 144#64} (s.rip + 7) := by
  change Effect s (step ⟨.lea .q .rax {base := some .rsi, disp := 144}, 7⟩ s) _ _
  constructor <;> simp_machine live <;> rfl

theorem site7 (s : Cpu) (live : s.ms = none) :
    Effect s (retire 7 s) {s.regs with rdx := s.mem.readSize .q (s.regs.rsi + 136#64)} (s.rip + 7) := by
  change Effect s (step ⟨.mov .q (.reg .rdx) (mem .rsi 136), 7⟩ s) _ _
  constructor <;> simp_machine live <;> rfl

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

end Discv5.Model.ResultRecord.X86_64
