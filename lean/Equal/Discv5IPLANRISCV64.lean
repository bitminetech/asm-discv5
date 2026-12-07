import Proofs.Discv5IPLANRISCV64Concurrency

namespace RISCV64.discv5_ip_lan

open LeanRV64D Discv5.IPLAN.RISCV64 Discv5.Baseline

theorem equal : Equal requirements := by
  constructor
  · intro place s t events entry finished
    exact (exact_completed entry finished).1.value
  · intro place s t events entry finished
    exact ⟨(exact_completed entry finished).1.kept, finished.2⟩
  · intro place s t events entry finished
    obtain ⟨run, rfl⟩ := exact_completed entry finished
    exact ⟨fun _ member => observations_granted entry member, run.memory⟩
  · intro place s entry
    obtain ⟨t, run⟩ := run_verified entry
    refine ⟨t, programTrace place s, run.completed, run.bounded, ?_, ?_⟩
    · intro other trace finished
      exact finished.1.unique run.completed.1 finished.2 run.returned
    · intro middle seen partialRun
      obtain ⟨tail, order, _⟩ := run.completed.1.prefix run.returned partialRun
      have bound := run.bounded
      rw [order, List.length_append] at bound
      omega
  · intro place s t events entry finished a b peer mid before after partialRun suffix order
    obtain ⟨run, traceEq⟩ := exact_completed entry finished
    exact run.script.patch_suffix entry.environment a b peer partialRun (traceEq.symm.trans order)
  · intro left right a b af bf ta tb ea eb pub ca cb
    exact ⟨(exact_completed ea ca).2.trans ((public_trace_exact pub).trans (exact_completed eb cb).2.symm),
      ca.2.trans ((congrArg some pub.link).trans cb.2.symm)⟩
  · intro left right a b af bf ta tb ea eb pub ca cb
    rw [(exact_completed ea ca).1.value, (exact_completed eb cb).1.value, pub.family, pub.address]
  · intro cost left right a b af bf ta tb ea eb pub ca cb
    rw [(exact_completed ea ca).2, (exact_completed eb cb).2, public_trace_exact pub]
  · intro place s t events entry finished
    obtain ⟨run, rfl⟩ := exact_completed entry finished
    exact ⟨run.kept, run.memory, fun _ member => observations_granted entry member⟩

end RISCV64.discv5_ip_lan
