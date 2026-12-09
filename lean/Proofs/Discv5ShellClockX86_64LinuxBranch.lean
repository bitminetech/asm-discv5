import Proofs.Discv5ShellClockX86_64LinuxChild

namespace Discv5.ShellClock.X86_64.Linux
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Linux (Grants)
open Discv5.ENREndpoint.X86_64 (region_offset)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def tested (s v : Cpu) : Cpu :=
  {v with
    flags := Flags.logic .q v.regs.rax (v.oracle.bits v.oracle.cursor) v.flags
    oracle := {v.oracle with cursor := v.oracle.cursor + 1}
    rip := pcAt s.rip 11}

def branched (s v : Cpu) (zero : Bool) : Cpu :=
  (tested s v).setRip (pcAt s.rip (if zero then 21 else 12))

theorem siteCanonical {g : Grants} {s : Cpu} (entry : Entry g s) (i : Slot) :
    canonical (pcAt s.rip i) = true := by
  have positive : ∀ i : Slot, 0 < width i := by decide +kernel
  have inside := slotByte entry i 0 (positive i)
  simp only [BitVec.add_zero] at inside
  exact (entry.codeGrant _ (Or.inl inside)).2

theorem test_and_branch {g : Grants} {s v : Cpu} (entry : Entry g s) (random : RandomCompletion)
    (live : v.ms = none) (pc : v.rip = pcAt s.rip 10) (stable : CodeStable s v)
    (zero : Bool) (check : (v.regs.rax == 0#64) = zero) :
    Replay random s.rip (continuation s) (output s) v
      [observe v 10, observe (tested s v) 11] (branched s v zero) := by
  have testEffect : step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ v = tested s v := by
    rw [step_test_reg_reg .q .rax .rax live, pc]
    simp only [tested, Cpu.getReg, Regs.get, Bool.false_eq_true, if_false, Value.trunc_q, BitVec.and_self]
    simp [pcAt, offset, offsets, BitVec.add_assoc]
    decide +kernel
  have first := userStep entry random 10 _ rfl live stable pc testEffect
  have condition : Cc.e.eval (tested s v).flags = zero := by
    change Value.isZero .q v.regs.rax = zero
    simpa only [Value.isZero, Value.trunc_q] using check
  have jump : step ⟨.jcc .e 29, 2⟩ (tested s v) = branched s v zero := by
    have canon : canonical ((tested s v).rip + 2#64 + 29#64) = true := by
      have eq : (tested s v).rip + 2#64 + 29#64 = pcAt s.rip 21 := by
        simp [tested, pcAt, offset, offsets, BitVec.add_assoc]
        decide +kernel
      rw [eq]
      exact siteCanonical entry 21
    rw [step_jcc (s := tested s v) (len := 2) .e 29 live (fun _ => canon), condition]
    cases zero <;> simp [branched, tested, Cpu.setRip, pcAt, offset, offsets, BitVec.add_assoc] <;> decide +kernel
  have testedLive : (tested s v).ms = none := live
  have testedStable : CodeStable s (tested s v) := stable
  have second := userStep entry random 11 _ rfl testedLive testedStable rfl jump
  exact first.append second

end Discv5.ShellClock.X86_64.Linux
