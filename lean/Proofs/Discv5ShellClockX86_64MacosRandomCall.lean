import Proofs.Discv5ShellClockX86_64MacosRandomSetup
import Proofs.Discv5ShellClockX86_64MacosSaved

namespace Discv5.ShellClock.X86_64.Macos
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.MacOS (Grants)
open Discv5.Bucket.X86_64 (call_effect)
open Discv5.ENREndpoint.X86_64 (region_offset)
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def called (s t : Cpu) : Cpu :=
  ((argLength s t).push .q (s.rip + 49#64)).setRip (rngThunk s.rip).base

theorem rng_call_target (base : Val) : base + 44#64 + 5#64 + 1544#64 = (rngThunk base).base := by
  simp [rngThunk, BitVec.add_assoc]

theorem thunk_canonical {g : Grants} {clockAPI rngAPI : Val} {s : Cpu}
    (entry : Entry g clockAPI rngAPI s) : canonical (rngThunk s.rip).base = true := by
  have valid : (rngThunk s.rip).Valid := entry.valid _ (by simp)
  have h := region_offset _ valid 0 (by change 0 < 6; decide)
  have inside : (rngThunk s.rip).Contains (rngThunk s.rip).base := by simpa using h
  exact (entry.codeGrant _ (Or.inr (Or.inr inside))).2

theorem rng_call_step {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu}
    (entry : Entry g clockAPI rngAPI s) (random : RandomCompletion)
    (live : t.ms = none) (stable : CodeStable s t) :
    Replay random rngAPI s.rip (continuation s) (output s) (argLength s t)
      [observe (argLength s t) (instruction 15)] (called s t) := by
  have facts := setup_facts s t live
  have code : CodeStable s (argLength s t) := by
    intro a inside
    rw [facts.2.2.2.1]
    exact stored_stable entry stable a inside
  have pc : (argLength s t).rip = pcAt s.rip 15 := rfl
  have guards := slot_guards entry 15 pc (entry.returnOutside _ (by simp))
  have canon : canonical ((argLength s t).rip + 5#64 + 1544#64) = true := by
    rw [pc]
    change canonical (s.rip + 44#64 + 5#64 + 1544#64) = true
    rw [rng_call_target]
    exact thunk_canonical entry
  have effect : step ⟨.call (.rel 1544), 5⟩ (argLength s t) = called s t := by
    change step ⟨.call (.rel (1544#64)), 5⟩ (argLength s t) = called s t
    rw [call_effect _ _ facts.2.1 canon, pc]
    change ((argLength s t).push .q (s.rip + 44#64 + 5#64)).setRip
      (s.rip + 44#64 + 5#64 + 1544#64) = _
    rw [rng_call_target]
    simp [called, BitVec.add_assoc]
  exact userStep (t := called s t) entry random 15 facts.2.1 guards.1 guards.2 code pc effect

theorem called_permitted (s t : Cpu) (live : t.ms = none) : CallPermitted (called s t) (output s) := by
  have facts := setup_facts s t live
  simpa [called, Cpu.push, Cpu.setRip, CallPermitted] using facts.2.2.2.2

/-- Before the native import, the direct call has only modified the caller's
return word and the explicitly borrowed timestamp. -/
theorem called_memory {g : Grants} {clockAPI rngAPI : Val} {s t : Cpu}
    (entry : Entry g clockAPI rngAPI s) (live : t.ms = none)
    (stack : t.regs.rsp = s.regs.rsp - 56#64)
    {a : Val} (outsideFrame : ¬(frame s.regs.rsp).Contains a)
    (outsideTick : ¬(tick s).Contains a) : (called s t).mem.read a = t.mem.read a := by
  have facts := setup_facts s t live
  have sp : (argLength s t).regs.rsp = t.regs.rsp := by
    simp [argLength, argPointer, stored, branched, tested, Cpu.setReg, Cpu.setRip,
      Regs.set, Value.writeView]
  change ((argLength s t).mem.writeSize .q ((argLength s t).regs.rsp - 8#64) (s.rip + 49#64)).read a = _
  rw [sp, stack]
  have addr : s.regs.rsp - 56#64 - 8#64 = Discv5.Bucket.X86_64.spillAddress s 8 := by
    simp [Discv5.Bucket.X86_64.spillAddress, BitVec.sub_sub]
  rw [addr, facts.2.2.2.1]
  change ((t.mem.writeSize .q (output s) t.regs.rax).writeSize .q _ _).read a = _
  unfold Mem.writeSize
  rw [Discv5.Bucket.X86_64.writeN_outside, Discv5.Bucket.X86_64.writeN_outside]
  · intro j hj eq
    exact outsideTick (eq ▸ region_offset _ (entry.valid (tick s) (by simp)) j (by change j < 8 at hj; change j < 40; omega))
  · intro j hj eq
    exact outsideFrame (eq ▸ slot_inside entry (n := 8) (by decide) (by decide) hj)

end Discv5.ShellClock.X86_64.Macos
