import Proofs.Discv5CandidateInsertX86_64Functional

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 4096

theorem functional_universal {a : Authority} {initial t : Cpu} {trace : List Access}
    (entry : Entry a initial) (run : NativeTrace initial.rip (continuation initial) initial trace t)
    (returned : t.rip = continuation initial) :
    ABIFrame initial t ∧
      (∀ p, ¬(stack initial).Contains p → ¬(tableLoan initial).Contains p → t.mem.read p = initial.mem.read p) ∧
      ambient t = ambient initial ∧
      t.regs.rax = (if (result initial).1 then 1#64 else 0#64) ∧ active initial t = (result initial).2 := by
  obtain ⟨u, witness, full, abi, frame, stable, ret, active⟩ := functional entry
  obtain ⟨same, _⟩ := run.unique full returned abi.1
  cases same
  exact ⟨abi, frame, stable, ret, active⟩

theorem native_termination {a : Authority} {initial : Cpu} (entry : Entry a initial) :
    ∃ (t : Cpu) (trace : List Access), NativeTrace initial.rip (continuation initial) initial trace t ∧
      t.rip = continuation initial ∧ NativeRun initial.rip (continuation initial) initial trace.length t ∧
      (∀ n u, NativeRun initial.rip (continuation initial) initial n u → ∃ k,
        NativeRun initial.rip (continuation initial) u k t ∧ n + k = trace.length) ∧
      (∀ n u, NativeRun initial.rip (continuation initial) initial n u → n < trace.length → ∃ v, NativeStep initial.rip u v) ∧
      (∀ u other, NativeTrace initial.rip (continuation initial) initial other u → u.rip = continuation initial → u = t ∧ other = trace) := by
  obtain ⟨t, trace, full, abi, _, _, _, _⟩ := functional entry
  exact ⟨t, trace, full, abi.1, full.run, fun _ _ run => full.extension abi.1 run,
    fun _ _ run short => full.progress abi.1 run short, fun _ _ run done => run.unique full done abi.1⟩

end Discv5.CandidateInsert.X86_64
