import Proofs.Discv5ShellNowLinuxRISCV64Concurrency

namespace RISCV64.Linux.discv5_shell_now

open Discv5.ShellNow.LinuxRISCV64 Discv5.Baseline

theorem equal : Equal requirements where
  reference := by
    intro place c s t trace entry done
    exact (exact_completed entry done).1.value
  abi := by
    intro place c s t trace entry done
    have witness := (exact_completed entry done).1
    exact ⟨witness.kept, witness.stack, done.2⟩
  memorySafety := by
    intro place c s t trace entry done
    obtain ⟨witness, exactTrace⟩ := exact_completed entry done
    refine ⟨?_, witness.frame⟩
    intro event member
    rw [exactTrace] at member
    exact observations_granted entry c member
  termination := by
    intro place c s entry
    obtain ⟨t, witness⟩ := run_verified entry c
    refine ⟨t, _, witness.finished, route_bound _ _ c, ?_, ?_⟩
    · intro other trace done
      exact done.1.unique witness.finished.1 done.2 witness.finished.2
    · intro mid trace execution
      obtain ⟨tail, positions, _⟩ := witness.finished.1.prefix witness.finished.2 execution
      have bound := route_bound (pc s) (sp s) c
      rw [positions, List.length_append] at bound
      omega
  concurrency := by
    intro place c s t trace entry done a b peer
    exact peer_outcome entry done a b peer
  publicTrace := by
    intro left right c d a b af bf ta tb ea eb pub ca cb
    exact ((exact_completed ea ca).2.trans (public_trace_exact pub)).trans (exact_completed eb cb).2.symm
  disclosure := by
    intro left right c d a b af bf ta tb ea eb pub ca cb
    rw [(exact_completed ea ca).1.value, (exact_completed eb cb).1.value, public_result pub]
  timing := by
    intro cost mulCost divCost left right c d a b af bf ta tb ea eb pub ca cb
    have trace : ta = tb :=
      ((exact_completed ea ca).2.trans (public_trace_exact pub)).trans (exact_completed eb cb).2.symm
    simp only [modeledCost, trace, pub.clock]
  effects := by
    intro place c s t trace entry done
    obtain ⟨witness, exactTrace⟩ := exact_completed entry done
    rw [exactTrace]
    exact ⟨route_call _ _ _, witness.kept.output, witness.kept.tags⟩

end RISCV64.Linux.discv5_shell_now
