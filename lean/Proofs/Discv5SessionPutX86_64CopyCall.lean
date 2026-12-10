import Proofs.Discv5SessionPutX86_64Observers
import Equal.Discv5CopyX86_64

namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline
set_option linter.unusedSimpArgs false

theorem copy_checked_call {base : Address} {grants : Discv5.Copy.X86_64.Grants}
    {initial : Cpu} (entry : Discv5.Copy.X86_64.Entry grants initial)
    (baseEq : initial.rip = copyTarget base) :
    ∃ final trace,
      Replay base (Discv5.Copy.X86_64.continuation initial) initial (trace.map copyObservation) final ∧
      Discv5.Copy.X86_64.Completed initial final trace ∧
      Discv5.Copy.X86_64.readBytes final.mem initial.regs.rdi initial.regs.rdx.toNat =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes initial.mem initial.regs.rsi initial.regs.rdx.toNat) ∧
      final.regs.rax = initial.regs.rdi + initial.regs.rdx ∧
      Discv5.Copy.X86_64.kept final = Discv5.Copy.X86_64.kept initial ∧
      final.regs.rsp = initial.regs.rsp + 8 ∧ final.rip = Discv5.Copy.X86_64.continuation initial ∧
      (∀ e ∈ trace, Discv5.Copy.X86_64.Granted grants initial e) ∧
      (∀ a, ¬(Discv5.Copy.X86_64.destination initial).Contains a → final.mem.read a = initial.mem.read a) := by
  obtain ⟨⟨final, trace, complete, _, _⟩, _, _⟩ := X86_64.discv5_copy.equal.termination grants initial entry
  have replay := copy_replay_lift (by simpa only [baseEq] using complete.1)
  have result := X86_64.discv5_copy.equal.reference grants initial final trace entry complete
  have abi := X86_64.discv5_copy.equal.abi grants initial final trace entry complete
  have safety := X86_64.discv5_copy.equal.memorySafety grants initial final trace entry complete
  exact ⟨final, trace, replay, complete, result.1, result.2, abi.1, abi.2.1, abi.2.2, safety.1, safety.2⟩


theorem copy_step_shape (s : Cpu) (i : Instr)
    (member : i ∈ Discv5.Copy.X86_64.instructions) :
    (Discv5.Copy.X86_64.observe s i).fetch = s.rip ∧
      0 < (Discv5.Copy.X86_64.observe s i).width := by
  simp only [Discv5.Copy.X86_64.instructions, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  all_goals simp [Discv5.Copy.X86_64.observe, Discv5.Copy.X86_64.loadCounter,
    Discv5.Copy.X86_64.copyBytes, Discv5.Copy.X86_64.setResult, Discv5.Copy.X86_64.ret]
  all_goals split <;> simp

theorem copy_replay_lift_at_stop {base childStop stop : Address}
    {grants : Discv5.Copy.X86_64.Grants} {initial s t : Cpu}
    {events : List Discv5.Copy.X86_64.Observation}
    (run : Discv5.Copy.X86_64.Retires (copyTarget base) childStop s events t)
    (safe : ∀ e ∈ events, Discv5.Copy.X86_64.Granted grants initial e)
    (outside : ¬(Discv5.Copy.X86_64.code initial).Contains stop) :
    Replay base stop s (events.map copyObservation) t := by
  induction run with
  | done => exact .done _
  | @next u v i tail live away fetched rest ih =>
    have shape := copy_step_shape u i (copy_fetch_member fetched)
    have granted := safe _ (List.mem_cons_self ..)
    have notStop : u.rip ≠ stop := by
      intro eq
      have belongs := (granted.1 0 shape.2).1
      simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, shape.1] at belongs
      exact outside (eq ▸ belongs)
    have tailSafe : ∀ e ∈ tail, Discv5.Copy.X86_64.Granted grants initial e :=
      fun e he => safe e (List.mem_cons_of_mem _ he)
    have agrees := copy_observer_agrees u i (copy_fetch_member fetched)
    simpa only [List.map_cons, ← agrees] using
      Replay.next live notStop (copy_fetch_agrees fetched) (ih tailSafe)

theorem copy_checked_call_at_stop {base stop : Address} {grants : Discv5.Copy.X86_64.Grants}
    {initial : Cpu} (entry : Discv5.Copy.X86_64.Entry grants initial)
    (baseEq : initial.rip = copyTarget base)
    (outside : ¬(Discv5.Copy.X86_64.code initial).Contains stop) :
    ∃ final trace,
      Replay base stop initial (trace.map copyObservation) final ∧
      Discv5.Copy.X86_64.Completed initial final trace ∧
      Discv5.Copy.X86_64.readBytes final.mem initial.regs.rdi initial.regs.rdx.toNat =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes initial.mem initial.regs.rsi initial.regs.rdx.toNat) ∧
      final.regs.rax = initial.regs.rdi + initial.regs.rdx ∧
      Discv5.Copy.X86_64.kept final = Discv5.Copy.X86_64.kept initial ∧
      final.regs.rsp = initial.regs.rsp + 8 ∧ final.rip = Discv5.Copy.X86_64.continuation initial ∧
      (∀ e ∈ trace, Discv5.Copy.X86_64.Granted grants initial e) ∧
      (∀ a, ¬(Discv5.Copy.X86_64.destination initial).Contains a → final.mem.read a = initial.mem.read a) := by
  obtain ⟨final, trace, _, complete, copied, result, kept, sp, pc, safety, frame⟩ :=
    copy_checked_call entry baseEq
  have run : Discv5.Copy.X86_64.Retires (copyTarget base)
      (Discv5.Copy.X86_64.continuation initial) initial trace final := by
    simpa [baseEq] using complete.1
  exact ⟨final, trace, copy_replay_lift_at_stop run safety outside,
    complete, copied, result, kept, sp, pc, safety, frame⟩

end Discv5.SessionPut.X86_64
