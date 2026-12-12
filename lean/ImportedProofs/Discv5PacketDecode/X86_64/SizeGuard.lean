import ImportedProofs.Discv5PacketDecode.X86_64.Image
import X86.Theorems

namespace Discv5.PacketDecode.X86_64

open X86

set_option maxRecDepth 8192

def minimumLength : Instr := ⟨.bin .cmp .q (.reg .r14) (.imm 63), 4⟩
def branchTooShort : Instr := ⟨.jcc .b 696, 6⟩
def maximumLength : Instr := ⟨.bin .cmp .q (.reg .r14) (.imm 1280), 7⟩
def branchTooLong : Instr := ⟨.jcc .a 683, 6⟩

theorem guard_decodes :
    decode archiveTemplate 30 = some minimumLength ∧
    decode archiveTemplate 34 = some branchTooShort ∧
    decode archiveTemplate 40 = some maximumLength ∧
    decode archiveTemplate 47 = some branchTooLong := by
  decide +kernel

def sizeGuard (s : Cpu) : Cpu :=
  let checked := step branchTooShort (step minimumLength s)
  if s.regs.r14.toNat < 63 then checked else step branchTooLong (step maximumLength checked)

private theorem cmp_state (s : Cpu) (n : Val) (width : Nat) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .r14) (.imm n), width⟩ s =
      { s with flags := Flags.sub .q s.regs.r14 n s.flags, rip := s.rip + BitVec.ofNat 64 width } := by
  rw [step_cmp_reg_imm .q .r14 _ live]
  simp [Cpu.getReg, Value.trunc_q, Regs.get]

private theorem carry64 (n k : Val) (prior : Flags) :
    (Flags.sub .q n k prior).cf = decide (n.toNat < k.toNat) := by
  simp [Flags.sub, Flags.subCF, Value.uval, Value.trunc_q]

private theorem zero64 (n k : Val) (prior : Flags) :
    (Flags.sub .q n k prior).zf = (n == k) := by
  simp only [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp [beq_iff_eq, BitVec.sub_eq_iff_eq_add]

private theorem above64 (n k : Val) (prior : Flags) :
    Cc.a.eval (Flags.sub .q n k prior) = decide (k.toNat < n.toNat) := by
  rw [Cc.eval, carry64, zero64]
  by_cases lo : n.toNat < k.toNat
  · have hi : ¬k.toNat < n.toNat := by omega
    simp [lo, hi]
  · by_cases eq : n = k
    · simp [eq]
    · have unequal : n.toNat ≠ k.toNat := fun eql => eq (BitVec.eq_of_toNat_eq eql)
      have hi : k.toNat < n.toNat := by omega
      simp [lo, eq, hi]

private theorem branch_state (s : Cpu) (live : s.ms = none) (cc : Cc) (disp : Val)
    (allowed : canonical (s.rip + 6#64 + disp) = true) :
    step ⟨.jcc cc disp, 6⟩ s =
      { s with rip := if cc.eval s.flags then s.rip + 6#64 + disp else s.rip + 6#64 } :=
  step_jcc (len := 6) cc disp live (fun _ => allowed)

/-- The two native length branches inspect the unsigned ByteList count. -/
theorem length_guard (base : Val) (s : Cpu) (atGuard : s.rip = base + 30#64)
    (live : s.ms = none) (rejectOK : canonical (base + 736#64) = true) :
    let out := sizeGuard s
    out.rip = (if s.regs.r14.toNat < 63 ∨ 1280 < s.regs.r14.toNat then base + 736#64 else base + 53#64) ∧
    out.mem = s.mem ∧ out.regs = s.regs ∧ out.ms = none := by
  let compared := {s with flags := Flags.sub .q s.regs.r14 63 s.flags, rip := base + 34#64}
  have minStep : step minimumLength s = compared := by
    simpa [minimumLength, compared, atGuard, BitVec.add_assoc] using cmp_state s 63 4 live
  have minPC : canonical (compared.rip + 6#64 + 696#64) = true := by
    simpa [compared, BitVec.add_assoc] using rejectOK
  have minTaken : Cc.b.eval compared.flags = decide (s.regs.r14.toNat < 63) := by
    simpa [compared, Cc.eval] using carry64 s.regs.r14 63 s.flags
  have low := branch_state compared live .b 696 minPC
  rw [minTaken] at low
  change step branchTooShort compared = _ at low
  by_cases short : s.regs.r14.toNat < 63
  · simp only [sizeGuard, if_pos short, minStep, low]
    simp [short, compared, BitVec.add_assoc, live]
  · let passed := {compared with rip := base + 40#64}
    have notTaken : step branchTooShort compared = passed := by
      rw [low]
      simp [short, compared, passed, BitVec.add_assoc]
    let second := {passed with flags := Flags.sub .q s.regs.r14 1280 passed.flags, rip := base + 47#64}
    have maxStep : step maximumLength passed = second := by
      simpa [maximumLength, second, passed, compared, BitVec.add_assoc] using cmp_state passed 1280 7 live
    have maxPC : canonical (second.rip + 6#64 + 683#64) = true := by
      simpa [second, BitVec.add_assoc] using rejectOK
    have maxTaken : Cc.a.eval second.flags = decide (1280 < s.regs.r14.toNat) := by
      simpa [second] using above64 s.regs.r14 1280 passed.flags
    have high := branch_state second live .a 683 maxPC
    rw [maxTaken] at high
    change step branchTooLong second = _ at high
    simp only [sizeGuard, if_neg short, minStep, notTaken, maxStep, high]
    simp [short, second, passed, compared,
      BitVec.add_assoc, live]

end Discv5.PacketDecode.X86_64
