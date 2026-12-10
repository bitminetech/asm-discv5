import Proofs.Discv5ShellClockX86_64MacosRandomMemory

namespace Discv5.ShellClock.X86_64.Macos
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.MacOS (Grants)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def rngTested (s u : Cpu) : Cpu :=
  {u with
    flags := Flags.logic .d (Value.trunc .d (u.getReg .d .rax &&& u.getReg .d .rax))
      (u.oracle.bits u.oracle.cursor) u.flags
    oracle := {u.oracle with cursor := u.oracle.cursor + 1}
    rip := pcAt s.rip 17}

def statusBranch (s u : Cpu) (failed : Bool) : Cpu :=
  (rngTested s u).setRip (pcAt s.rip (if failed then 19 else 18))

theorem rngSiteCanonical {g : Grants} {clockAPI rngAPI : Val} {s : Cpu}
    (entry : Entry g clockAPI rngAPI s) (i : Slot) : canonical (pcAt s.rip i) = true := by
  exact (entry.codeGrant _ (Or.inl (slot_in_text entry i))).2

theorem status_branch {g : Grants} {clockAPI rngAPI : Val} {s u : Cpu}
    (entry : Entry g clockAPI rngAPI s) (r : RandomCompletion)
    (live : u.ms = none) (pc : u.rip = pcAt s.rip 16) (stable : CodeStable s u)
    (failed : Bool) (check : Cc.ne.eval (rngTested s u).flags = failed) :
    Replay r rngAPI s.rip (continuation s) (output s) u
      [observe u (instruction 16), observe (rngTested s u) (instruction 17)] (statusBranch s u failed) := by
  have test : step ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ u = rngTested s u := by
    rw [step_test_reg_reg .d .rax .rax live, pc]
    simp [rngTested, pcAt, offsets, BitVec.add_assoc]
    decide +kernel
  have guards21 := slot_guards entry 16 pc (entry.returnOutside _ (by simp))
  have first := userStep (t := rngTested s u) entry r 16 live guards21.1 guards21.2 stable pc test
  have jump : step ⟨.jcc .ne 2, 2⟩ (rngTested s u) = statusBranch s u failed := by
    have canon : canonical ((rngTested s u).rip + 2#64 + 2#64) = true := by
      have eq : (rngTested s u).rip + 2#64 + 2#64 = pcAt s.rip 19 := by
        simp [rngTested, pcAt, offsets, BitVec.add_assoc]
        decide +kernel
      rw [eq]
      exact rngSiteCanonical entry 19
    rw [step_jcc (s := rngTested s u) (len := 2) .ne 2 live (fun _ => canon), check]
    cases failed <;> simp [statusBranch, rngTested, Cpu.setRip, pcAt, offsets, BitVec.add_assoc] <;> decide +kernel
  have guards22 := slot_guards entry 17 (show (rngTested s u).rip = pcAt s.rip 17 from rfl)
    (entry.returnOutside _ (by simp))
  have second := userStep (s := rngTested s u) (t := statusBranch s u failed) entry r 17 live guards22.1 guards22.2 stable rfl jump
  exact first.append second

theorem status_condition (s u : Cpu) (status : BitVec 32)
    (value : u.regs.rax = status.zeroExtend 64) :
    Cc.ne.eval (rngTested s u).flags = (!(status == 0#32)) := by
  simp only [rngTested, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Cpu.getReg, Regs.get, value]
  apply Bool.eq_iff_iff.mpr
  simp [Value.trunc, Size.mask]
  have masked : status.setWidth 64 &&& 4294967295#64 = status.setWidth 64 := by
    change status.setWidth 64 &&& (0xffffffff#32).setWidth 64 = _
    rw [← BitVec.setWidth_and]
    change (status &&& BitVec.allOnes 32).setWidth 64 = _
    rw [BitVec.and_allOnes]
  simp only [masked]
  constructor
  · intro h zero
    apply h
    simp [zero]
  · intro h zero
    apply h
    have z := congrArg (fun x : BitVec 64 => x.truncate 32) zero
    simpa using z

end Discv5.ShellClock.X86_64.Macos
