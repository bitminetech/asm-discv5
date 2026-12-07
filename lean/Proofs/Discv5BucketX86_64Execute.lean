import Proofs.Discv5BucketX86_64Replay

set_option linter.unusedSimpArgs false
set_option maxRecDepth 4000

namespace Discv5.Bucket.X86_64

open X86 Discv5.Baseline

private theorem full_mask (x : Val) : x &&& Size.mask .q = x := BitVec.and_allOnes

theorem push_effect (s : Cpu) (register : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.push .q (.reg register), len⟩ s =
      (s.push .q (s.regs.get register)).setRip (s.rip + BitVec.ofNat 64 len) := by
  change (if s.stopped then s else
    (s.push .q (s.getReg .q register)).setRip (s.rip + BitVec.ofNat 64 len)) = _
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, Cpu.getReg,
    Value.trunc, full_mask]

theorem pop_effect (s : Cpu) (register : GPR) (len : Nat) (live : s.ms = none) :
    step ⟨.pop .q (.reg register), len⟩ s =
      ((s.setReg .q .rsp (s.regs.rsp + 8#64)).setReg .q register
        (s.mem.readSize .q s.regs.rsp)).setRip (s.rip + BitVec.ofNat 64 len) := by
  change (if s.stopped then s else
    ((s.popValue .q).2.setReg .q register (s.popValue .q).1).setRip (s.rip + BitVec.ofNat 64 len)) = _
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false]
  rfl

theorem immediate_add (s : Cpu) (register : GPR) (n : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .add .q (.reg register) (.imm n), len⟩ s =
      (((s.setFlags (Flags.add .q (s.regs.get register) n s.flags)).setReg .q register
        (s.regs.get register + n)).setRip (s.rip + BitVec.ofNat 64 len)) := by
  change (if s.stopped then s else
    (((s.setFlags (Flags.add .q (s.getReg .q register) (Value.trunc .q n) s.flags)).setReg .q register
      (Flags.addResult .q (s.getReg .q register) (Value.trunc .q n))).setRip (s.rip + BitVec.ofNat 64 len))) = _
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, Cpu.getReg,
    Flags.addResult, Value.trunc, full_mask]

theorem immediate_sub (s : Cpu) (register : GPR) (n : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.bin .sub .q (.reg register) (.imm n), len⟩ s =
      (((s.setFlags (Flags.sub .q (s.regs.get register) n s.flags)).setReg .q register
        (s.regs.get register - n)).setRip (s.rip + BitVec.ofNat 64 len)) := by
  change (if s.stopped then s else
    (((s.setFlags (Flags.sub .q (s.getReg .q register) (Value.trunc .q n) s.flags)).setReg .q register
      (Flags.subResult .q (s.getReg .q register) (Value.trunc .q n))).setRip (s.rip + BitVec.ofNat 64 len))) = _
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, Cpu.getReg,
    Flags.subResult, Value.trunc, full_mask]

theorem call_effect (s : Cpu) (displacement : Val) (live : s.ms = none)
    (canonicalTarget : canonical (s.rip + 5#64 + displacement) = true) :
    step ⟨.call (.rel displacement), 5⟩ s =
      (s.push .q (s.rip + 5#64)).setRip (s.rip + 5#64 + displacement) := by
  change (if s.stopped then s else
    if canonical (s.rip + 5#64 + displacement) then _ else _) = _
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, canonicalTarget, if_pos]

theorem return_effect (s : Cpu) (live : s.ms = none)
    (canonicalTarget : canonical (continuation s) = true) :
    step ⟨.ret, 1⟩ s = (s.setReg .q .rsp (s.regs.rsp + 8#64)).setRip (continuation s) := by
  change (if s.stopped then s else if canonical (continuation s) then _ else _) = _
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, canonicalTarget, if_pos]
  rfl

def zeroed (s : Cpu) : Cpu :=
  let (af, next) := s.undefBit
  ((next.setFlags (Flags.logic .d 0#64 af next.flags)).setReg .d .rcx 0#64).setRip (s.rip + 2#64)

theorem xor_zero (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ s = zeroed s := by
  change (if s.stopped then s else
    let res := Value.trunc .d (s.getReg .d .rcx ^^^ s.getReg .d .rcx)
    let (af, next) := s.undefBit
    ((next.setFlags (Flags.logic .d res af next.flags)).setReg .d .rcx res).setRip (s.rip + 2#64)) = _
  simp only [Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false,
    BitVec.xor_self, Value.trunc, BitVec.zero_and, zeroed]

private theorem sub_flags (x : Val) (f : Flags) :
    (Flags.sub .q x 240 f).cf = decide (x.toNat < 240) ∧
    (Flags.sub .q x 240 f).zf = (x == 240#64) := by
  constructor
  · simp [Flags.sub, Flags.subCF, Value.uval, Value.trunc, full_mask]
  · simp only [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc, full_mask]
    apply Bool.eq_iff_iff.mpr
    simp [beq_iff_eq, BitVec.sub_eq_iff_eq_add]

theorem select_result (d : Val) (f : Flags) :
    (if Cc.be.eval (Flags.sub .q d 240 f) then 0 else d - 240#64) =
      BitVec.ofNat 64 (d.toNat - 240) := by
  obtain ⟨carry, zero⟩ := sub_flags d f
  rw [Cc.eval, carry, zero]
  by_cases below : d.toNat < 240
  · simp [below, Nat.sub_eq_zero_of_le (Nat.le_of_lt below)]
  have noborrow : 240 ≤ d.toNat := by omega
  have diff : d - 240#64 = BitVec.ofNat 64 (d.toNat - 240) := by
    apply BitVec.eq_of_toNat_eq
    have n : (240#64).toNat ≤ d.toNat := noborrow
    rw [BitVec.toNat_sub_of_le n, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) d.isLt)).symm
  by_cases eq : d = 240#64
  · simp [eq]
  · simp [below, eq, diff]

def lowered (s : Cpu) : Cpu :=
  (((zeroed s).setFlags (Flags.sub .q (zeroed s).regs.rax 240 (zeroed s).flags)).setReg
    .q .rax ((zeroed s).regs.rax - 240#64)).setRip (s.rip + 8#64)

def selected (s : Cpu) : Cpu :=
  ((lowered s).setReg .q .rax (BitVec.ofNat 64 (s.regs.rax.toNat - 240))).setRip (s.rip + 12#64)

theorem conditional_select (s : Cpu) (live : s.ms = none) :
    step ⟨.cmov .be .q .rax (.reg .rcx), 4⟩ (lowered s) = selected s := by
  have running : (lowered s).ms = none := live
  change (if (lowered s).stopped then lowered s else
    (((lowered s).setReg .q .rax (if Cc.be.eval (lowered s).flags then
      (lowered s).getReg .q .rcx else (lowered s).getReg .q .rax)).setRip ((lowered s).rip + 4#64))) = _
  simp only [Cpu.stopped, running, Option.isSome_none, Bool.false_eq_true, if_false]
  have rcx : (lowered s).getReg .q .rcx = 0 := by
    simp [lowered, zeroed, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Cpu.getReg, Regs.set,
      Regs.get, Value.writeView, Value.trunc, Size.mask]
  have rax : (lowered s).getReg .q .rax = s.regs.rax - 240#64 := by
    simp [lowered, zeroed, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Cpu.setReg, Cpu.getReg, Regs.set,
      Regs.get, Value.writeView, Value.trunc, full_mask]
  have flags : (lowered s).flags = Flags.sub .q s.regs.rax 240 (zeroed s).flags := rfl
  rw [rcx, rax, flags, select_result]
  simp only [selected, lowerPC]
where
  lowerPC (s : Cpu) : (lowered s).rip + 4#64 = s.rip + 12#64 := by
    change s.rip + 8#64 + 4#64 = s.rip + 12#64
    rw [BitVec.add_assoc]
    rfl

end Discv5.Bucket.X86_64
