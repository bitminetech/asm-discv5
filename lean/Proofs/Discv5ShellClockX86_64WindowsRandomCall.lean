import Proofs.Discv5ShellClockX86_64WindowsSetup

namespace Discv5.ShellClock.X86_64.Windows
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Windows (Grants)
open Discv5.Bucket.X86_64 (call_effect)
open Discv5.ENREndpoint.X86_64 (region_offset)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def called (s t : Cpu) : Cpu :=
  ((argFlags s t).push .q (s.rip + 58#64)).setRip (rngThunk s.rip).base

theorem rng_call_target (base : Val) : base + 53#64 + 5#64 + 3814#64 = (rngThunk base).base := by
  simp [rngThunk, BitVec.add_assoc]

theorem thunk_canonical {g : Grants} {clockAPI rngAPI : Val} {s : Cpu}
    (entry : Entry g clockAPI rngAPI s) : canonical (rngThunk s.rip).base = true := by
  have valid : (rngThunk s.rip).Valid := entry.valid _ (by simp)
  have h := region_offset _ valid 0 (by change 0 < 6; decide)
  have inside : (rngThunk s.rip).Contains (rngThunk s.rip).base := by simpa using h
  exact (entry.codeGrant _ (Or.inr (Or.inr (Or.inl inside)))).2

theorem rng_call_step {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu}
    (entry : Entry g clockAPI rngAPI s) (random : RandomCompletion)
    (live : t.ms = none) (stable : CodeStable s t) :
    Replay random rngAPI s.rip (continuation s) (output s) (argFlags s t)
      [observe (argFlags s t) (instruction 20)] (called s t) := by
  have facts := setup_facts s t live
  have code : CodeStable s (argFlags s t) := by
    intro a inside
    rw [facts.2.2.2.2.2.2.2.1]
    exact stored_stable entry stable a inside
  have pc : (argFlags s t).rip = pcAt s.rip 20 := rfl
  have guards := slot_guards entry 20 pc (entry.returnOutside _ (by simp))
  have canon : canonical ((argFlags s t).rip + 5#64 + 3814#64) = true := by
    rw [pc]
    change canonical (s.rip + 53#64 + 5#64 + 3814#64) = true
    rw [rng_call_target]
    exact thunk_canonical entry
  have effect : step ⟨.call (.rel 3814), 5⟩ (argFlags s t) = called s t := by
    change step ⟨.call (.rel (3814#64)), 5⟩ (argFlags s t) = called s t
    rw [call_effect _ _ facts.2.2.2.1 canon, pc]
    change ((argFlags s t).push .q (s.rip + 53#64 + 5#64)).setRip
      (s.rip + 53#64 + 5#64 + 3814#64) = _
    rw [rng_call_target]
    simp [called, BitVec.add_assoc]
  exact userStep (t := called s t) entry random 20 facts.2.2.2.1 guards.1 guards.2 code pc effect

theorem called_permitted (s t : Cpu) (live : t.ms = none) : CallPermitted (called s t) (output s) := by
  have facts := setup_facts s t live
  simpa [called, Cpu.push, Cpu.setRip, CallPermitted] using facts.2.2.2.2.2.2.2.2

/-- Before the native import, the direct call has only modified the caller's
return word and the explicitly borrowed timestamp. -/
theorem called_memory {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu}
    (entry : Entry g clockAPI rngAPI s) (live : t.ms = none)
    (stack : t.regs.rsp = s.regs.rsp - 88#64)
    {a : Val} (outsideFrame : ¬(frame s.regs.rsp).Contains a)
    (outsideTick : ¬(tick s).Contains a) : (called s t).mem.read a = t.mem.read a := by
  have facts := setup_facts s t live
  have sp : (argFlags s t).regs.rsp = t.regs.rsp := by
    simp [argFlags, argLength, argPointer, zeroHandle, stored, afterNops, Cpu.setReg, Cpu.setRip,
      Regs.set, Value.writeView]
  change ((argFlags s t).mem.writeSize .q ((argFlags s t).regs.rsp - 8#64) (s.rip + 58#64)).read a = _
  rw [sp, stack]
  have addr : s.regs.rsp - 88#64 - 8#64 = Discv5.Bucket.X86_64.spillAddress s 12 := by
    simp [Discv5.Bucket.X86_64.spillAddress, BitVec.sub_sub]
  rw [addr, facts.2.2.2.2.2.2.2.1]
  change ((t.mem.writeSize .q (output s) t.regs.rax).writeSize .q _ _).read a = _
  unfold Mem.writeSize
  rw [Discv5.Bucket.X86_64.writeN_outside, Discv5.Bucket.X86_64.writeN_outside]
  · intro j hj eq
    exact outsideTick (eq ▸ region_offset _ (entry.valid (tick s) (by simp)) j (by change j < 8 at hj; change j < 40; omega))
  · intro j hj eq
    exact outsideFrame (eq ▸ slot_inside entry (n := 12) (by decide) (by decide) hj)

end Discv5.ShellClock.X86_64.Windows
