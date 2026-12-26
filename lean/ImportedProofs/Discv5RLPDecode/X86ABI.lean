import ImportedProofs.Discv5RLPDecode.X86Supplier
import ImportedProofs.Discv5RLPDecode.X86Expected

namespace Discv5.RLPDecode.X86
open _root_.X86 Rlp.X86_64

private theorem ambient_ite (p : Prop) [Decidable p] (a b : Cpu) :
    ambient (if p then a else b) = if p then ambient a else ambient b := by
  split <;> rfl

@[simp] private theorem ambient_halt (s : Cpu) (e : MsErr) :
    ambient (s.halt e) = ambient s := by
  unfold Cpu.halt
  split <;> rfl

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 9000 in
private theorem step_ambient (s : Cpu) (form : Form) (length : Nat) :
    ambient (step ⟨form.operation, length⟩ s) = ambient s := by
  cases form <;> simp only [Form.operation, step, Cpu.stopped, ambient_ite]
  all_goals repeat cases_type Operand BinKind
  all_goals simp [ambient_ite, Cpu.setRip, Cpu.setReg, Cpu.writeMem,
    Cpu.writeOperand, Cpu.readOperand, Cpu.push, Cpu.popValue, Cpu.setRipChecked,
    Cpu.undefBits, Cpu.undefBit, Cpu.setFlags, bitScanStep, Oracle.draw]
  all_goals simp_all [ambient, Cpu.halt, Cpu.setRip]
  all_goals repeat (first | split | intro _)
  all_goals first | rfl | simp_all [ambient, Cpu.halt]

private theorem stepLoaded_ambient {base : Val} {allowed : Access → Bool} {s t : Cpu}
    {f : Form} {e : Event} (retired : stepLoaded base allowed s = some (f, e, t)) :
    ambient t = ambient s := by
  unfold stepLoaded at retired
  cases hstop : s.stopped
  · cases hform : fetchForm base s with
    | none => simp [hstop, hform, guard] at retired
    | some x =>
      rcases x with ⟨actual, width⟩
      cases hpermit : (observation actual width s).accesses.all allowed
      · simp [-List.all_eq_true, hstop, hform, hpermit, guard] at retired
      · cases hnext : (step ⟨actual.operation, width⟩ s).stopped
        · simp [-List.all_eq_true, hstop, hform, hpermit, hnext, guard] at retired
          obtain ⟨_, _, rfl⟩ := retired
          exact step_ambient _ _ _
        · simp [-List.all_eq_true, hstop, hform, hpermit, hnext, guard] at retired
  · simp [hstop, guard] at retired

private theorem run_ambient {base : Val} {allowed : Access → Bool} {schedule : Schedule}
    {fuel depth tick : Nat} {s t : Cpu} {events : List Event}
    (run : runUntilReturn base allowed schedule fuel depth tick s = some (t, events)) :
    ambient t = ambient s := by
  induction fuel generalizing depth tick s t events with
  | zero => simp [runUntilReturn] at run
  | succ fuel ih =>
    let ready := { s with mem := schedule tick s }
    change (do
      let (form, event, next) ← stepLoaded base allowed ready
      if form = .ret ∧ depth = 0 then
        return (next, [event])
      else
        let (out, trace) ← runUntilReturn base allowed schedule fuel (form.depthAfter depth) (tick + 1) next
        return (out, event :: trace)) = some (t, events) at run
    cases retired : stepLoaded base allowed ready with
    | none => simp [retired] at run
    | some got =>
      obtain ⟨form, event, next⟩ := got
      have preserved := stepLoaded_ambient retired
      by_cases returned : form = .ret ∧ depth = 0
      · simp [retired, returned] at run
        exact (congrArg ambient run.1.symm).trans preserved
      · cases tail : runUntilReturn base allowed schedule fuel (form.depthAfter depth) (tick + 1) next with
        | none => simp [retired, returned, tail] at run
        | some out =>
          rcases out with ⟨final, trace⟩
          simp [retired, returned, tail] at run
          exact (congrArg ambient run.1.symm).trans ((ih tail).trans preserved)

theorem scheduled_ambient {p : Rlp.Baseline.Placement} {a : Crypto.Baseline.Authority}
    {external : Nat → Crypto.Baseline.Memory → Crypto.Baseline.Memory}
    {fuel : Nat} {s t : Cpu} {events : List Rlp.Baseline.Event}
    (run : scheduledRun p a external fuel s = some (t, events)) :
    ambient t = ambient s := by
  unfold scheduledRun at run
  cases raw : runUntilReturn p.code.base (permits a) (resume external) fuel 0 0 s with
  | none => simp [raw] at run
  | some out =>
    rcases out with ⟨final, trace⟩
    simp [raw] at run
    exact (congrArg ambient run.1.symm).trans (run_ambient raw)

theorem equal : Equal target := by
  refine ⟨?_, x86Supplier.frame, x86Supplier.publicTrace, x86Supplier.publicOutput⟩
  intro i p a initial peer entry keep
  obtain ⟨final, events, run, returned, result, steps, safe, effects, timing, disclosure, input, code⟩ :=
    x86Supplier.execution i p a initial peer entry keep
  exact ⟨final, events, run, ⟨returned, scheduled_ambient run⟩, result, steps, safe, effects,
    timing, disclosure, input, code⟩

end Discv5.RLPDecode.X86
