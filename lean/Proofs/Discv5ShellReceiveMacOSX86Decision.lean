import Proofs.Discv5ShellReceiveMacOSX86Linked
import X86.Theorems
import Proofs.Discv5ShellReceiveMacOSAbsoluteClock

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.ShellReceive.MacOSAbsoluteClock (modulus threshold horizon)

def maxMillisecond : Val := 18446744073709

theorem horizon_site :
    linkedSites[12]! = ([0x48, 0xb9, 0xed, 0xb5, 0xa0, 0xf7, 0xc6, 0x10, 0, 0],
      ⟨.mov .q (.reg .rcx) (.imm maxMillisecond), 10⟩) := by decide +kernel

theorem deadline_branch_sites :
    ((linkedSites.drop 13).take 5).map Prod.snd =
      [⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩,
       ⟨.jcc .a 623, 6⟩,
       ⟨.bin .cmp .q (.reg .rdx) (.reg .rax), 3⟩,
       ⟨.jcc .be 621, 6⟩,
       ⟨.imulr .q .r15 (.reg .rdx) (some 1000000), 7⟩] := by decide +kernel

private theorem sub_carry (left right : Val) (flags : Flags) :
    (Flags.sub .q left right flags).cf = decide (left.toNat < right.toNat) := by
  have mask (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
  simp [Flags.sub, Flags.subCF, Value.uval, Value.trunc, Size.mask, mask]

theorem sub_zero (left right : Val) (flags : Flags) :
    (Flags.sub .q left right flags).zf = decide (left = right) := by
  have mask (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
  simp [Flags.sub, Flags.subResult, Flags.fromResult, Value.isZero, Value.trunc, Size.mask, mask]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro equal
    simpa only [BitVec.add_zero, BitVec.zero_add, BitVec.sub_add_cancel] using
      congrArg (fun value => value + right) equal
  · intro equal
    rw [equal, BitVec.sub_self]

theorem unsigned_above (left right : Val) (flags : Flags) :
    Cc.a.eval (Flags.sub .q left right flags) = decide (right.toNat < left.toNat) := by
  change (!(Flags.sub .q left right flags).cf && !(Flags.sub .q left right flags).zf) = _
  rw [sub_carry, sub_zero]
  by_cases equal : left = right
  · subst right
    simp
  · have unequal : left.toNat ≠ right.toNat := fun same => equal (BitVec.eq_of_toNat_eq same)
    by_cases lower : left.toNat < right.toNat
    · simp [lower, equal, show ¬ right.toNat < left.toNat by omega]
    · simp [lower, equal, show right.toNat < left.toNat by omega]

theorem unsigned_below_or_equal (left right : Val) (flags : Flags) :
    Cc.be.eval (Flags.sub .q left right flags) = decide (left.toNat ≤ right.toNat) := by
  change ((Flags.sub .q left right flags).cf || (Flags.sub .q left right flags).zf) = _
  rw [sub_carry, sub_zero]
  by_cases equal : left = right
  · subst right
    simp
  · have unequal : left.toNat ≠ right.toNat := fun same => equal (BitVec.eq_of_toNat_eq same)
    by_cases lower : left.toNat < right.toNat
    · simp [lower, equal, show left.toNat ≤ right.toNat by omega]
    · simp [lower, equal, show ¬ left.toNat ≤ right.toNat by omega]

theorem intel_horizon_exact : maxMillisecond.toNat = horizon 1 := by decide +kernel

theorem intel_absolute_tick (deadline : Val) (reachable : deadline.toNat ≤ horizon 1) :
    (deadline * 1000000).toNat = threshold deadline.toNat 1 := by
  have width : threshold deadline.toNat 1 < modulus := by
    have limit : deadline.toNat ≤ 18446744073709 := reachable
    change deadline.toNat * 1000000 < 18446744073709551616
    omega
  rw [BitVec.toNat_mul]
  exact Nat.mod_eq_of_lt width

theorem horizon_dispatch (s : Cpu) (live : s.ms = none)
    (destination : canonical (s.rip + 632) = true) :
    let compared := step ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩ s
    (step ⟨.jcc .a 623, 6⟩ compared).rip =
      if s.regs.rcx.toNat < s.regs.rdx.toNat then s.rip + 632 else s.rip + 9 := by
  have cmp : step ⟨.bin .cmp .q (.reg .rdx) (.reg .rcx), 3⟩ s =
      {s with rip := s.rip + 3, flags := Flags.sub .q s.regs.rdx s.regs.rcx s.flags} := by
    have full (v : Val) : Value.trunc .q v = v := BitVec.and_allOnes
    simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
      Cpu.setFlags, Cpu.setRip, Regs.get, full]
  rw [cmp]
  dsimp only
  let compared : Cpu := {s with rip := s.rip + 3, flags := Flags.sub .q s.regs.rdx s.regs.rcx s.flags}
  change (step ⟨.jcc .a 623, 6⟩ compared).rip = _
  rw [step_jcc (s := compared) (len := 6) .a 623 live (by
    intro _
    change canonical (s.rip + 3 + 6 + 623) = true
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using destination)]
  change (if Cc.a.eval (Flags.sub .q s.regs.rdx s.regs.rcx s.flags) then s.rip + 3 + 6 + 623
     else s.rip + 3 + 6) = _
  rw [unsigned_above]
  simp [BitVec.add_assoc, BitVec.reduceAdd]

theorem deadline_dispatch (s : Cpu) (live : s.ms = none)
    (destination : canonical (s.rip + 630) = true) :
    let compared := step ⟨.bin .cmp .q (.reg .rdx) (.reg .rax), 3⟩ s
    (step ⟨.jcc .be 621, 6⟩ compared).rip =
      if s.regs.rdx.toNat ≤ s.regs.rax.toNat then s.rip + 630 else s.rip + 9 := by
  have cmp : step ⟨.bin .cmp .q (.reg .rdx) (.reg .rax), 3⟩ s =
      {s with rip := s.rip + 3, flags := Flags.sub .q s.regs.rdx s.regs.rax s.flags} := by
    have full (v : Val) : Value.trunc .q v = v := BitVec.and_allOnes
    simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
      Cpu.setFlags, Cpu.setRip, Regs.get, full]
  rw [cmp]
  dsimp only
  let compared : Cpu := {s with rip := s.rip + 3, flags := Flags.sub .q s.regs.rdx s.regs.rax s.flags}
  change (step ⟨.jcc .be 621, 6⟩ compared).rip = _
  rw [step_jcc (s := compared) (len := 6) .be 621 live (by
    intro _
    change canonical (s.rip + 3 + 6 + 621) = true
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using destination)]
  change (if Cc.be.eval (Flags.sub .q s.regs.rdx s.regs.rax s.flags) then s.rip + 3 + 6 + 621
     else s.rip + 3 + 6) = _
  rw [unsigned_below_or_equal]
  simp [BitVec.add_assoc, BitVec.reduceAdd]

end Discv5.ShellReceive.MacOS.X86_64
