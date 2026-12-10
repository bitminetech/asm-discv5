import Proofs.Discv5ShellClockX86_64WindowsStatus

namespace Discv5.ShellClock.X86_64.Windows
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Windows (Grants)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def cleared (s u : Cpu) : Cpu :=
  let v := statusBranch s u false
  let w := v.setReg .d .rbp 0
  {w with
    flags := Flags.logic .d 0 (v.oracle.bits v.oracle.cursor) v.flags
    oracle := {v.oracle with cursor := v.oracle.cursor + 1}
    rip := pcAt s.rip 24}

theorem clear_replay {g : Grants} {clockAPI rngAPI : Val} {s u : Cpu}
    (entry : Entry g clockAPI rngAPI s) (r : RandomCompletion)
    (live : u.ms = none) (stable : CodeStable s u) :
    Replay r rngAPI s.rip (continuation s) (output s) (statusBranch s u false)
      [observe (statusBranch s u false) (instruction 23)] (cleared s u) := by
  have run : step ⟨.bin .xor .d (.reg .rbp) (.reg .rbp), 2⟩ (statusBranch s u false) = cleared s u := by
    rw [step_xor_reg_reg (s := statusBranch s u false) (len := 2) .d .rbp .rbp live]
    simp [cleared, statusBranch, tested, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView,
      Cpu.getReg, Regs.get, BitVec.xor_self, Value.trunc, pcAt, offsets, BitVec.add_assoc]
    decide +kernel
  have pc : (statusBranch s u false).rip = pcAt s.rip 23 := rfl
  have guards := slot_guards entry 23 pc (entry.returnOutside _ (by simp))
  exact userStep (s := statusBranch s u false) entry r 23 live guards.1 guards.2 stable pc run

end Discv5.ShellClock.X86_64.Windows
