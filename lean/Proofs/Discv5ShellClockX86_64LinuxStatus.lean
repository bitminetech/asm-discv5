import Proofs.Discv5ShellClockX86_64LinuxRandomMemory

namespace Discv5.ShellClock.X86_64.Linux
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Linux (Grants)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def compared (s u : Cpu) : Cpu :=
  {u with
    flags := Flags.sub .q u.regs.rax 32 u.flags
    rip := pcAt s.rip 19}
def statusBranch (s u : Cpu) (short : Bool) : Cpu :=
  (compared s u).setRip (pcAt s.rip (if short then 21 else 20))

theorem cmp_zero (x : Val) (f : Flags) : (Flags.sub .q x 32 f).zf = (x == 32#64) := by
  simp only [Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, Value.trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp [beq_iff_eq, BitVec.sub_eq_iff_eq_add]

theorem status_branch {g : Grants} {s u : Cpu} (entry : Entry g s) (r : RandomCompletion)
    (live : u.ms = none) (pc : u.rip = pcAt s.rip 18) (stable : CodeStable s u)
    (short : Bool) (check : (!(u.regs.rax == 32#64)) = short) :
    Replay r s.rip (continuation s) (output s) u
      [observe u 18, observe (compared s u) 19] (statusBranch s u short) := by
  have cmp : step ⟨.bin .cmp .q (.reg .rax) (.imm 32), 4⟩ u = compared s u := by
    rw [step_cmp_reg_imm .q .rax 32 live, pc]
    simp [compared, Cpu.setFlags, Cpu.setRip, Cpu.getReg, Regs.get, Value.trunc_q,
      pcAt, offset, offsets, BitVec.add_assoc]
    decide +kernel
  have first := userStep entry r 18 _ rfl live stable pc cmp
  have condition : Cc.ne.eval (compared s u).flags = short := by
    change (!(Flags.sub .q u.regs.rax 32 u.flags).zf) = short
    rw [cmp_zero]
    exact check
  have jump : step ⟨.jcc .ne 2, 2⟩ (compared s u) = statusBranch s u short := by
    have canon : canonical ((compared s u).rip + 2#64 + 2#64) = true := by
      have eq : (compared s u).rip + 2#64 + 2#64 = pcAt s.rip 21 := by
        simp [compared, pcAt, offset, offsets, BitVec.add_assoc]
        decide +kernel
      rw [eq]
      exact siteCanonical entry 21
    rw [step_jcc (s := compared s u) (len := 2) .ne 2 live (fun _ => canon), condition]
    cases short <;> simp [statusBranch, compared, Cpu.setRip, pcAt, offset, offsets, BitVec.add_assoc] <;> decide +kernel
  have comparedLive : (compared s u).ms = none := live
  have comparedStable : CodeStable s (compared s u) := stable
  have second := userStep entry r 19 _ rfl comparedLive comparedStable rfl jump
  exact first.append second

end Discv5.ShellClock.X86_64.Linux
