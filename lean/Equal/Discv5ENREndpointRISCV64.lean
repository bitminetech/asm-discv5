import Proofs.Discv5ENREndpointRISCV64Output
import Proofs.Discv5ENREndpointRISCV64Concurrency
import Proofs.Discv5ENREndpointRISCV64Observations
import Proofs.Discv5ENREndpointEthLib

namespace RISCV64.discv5_enr_endpoint

open Discv5.ENREndpoint Discv5.ENREndpoint.RISCV64 Discv5.Baseline

theorem equal : Equal requirements where
  reference := by
    intro place s t events entry completed
    have verified := (exact_completed entry completed).1
    refine ⟨⟨verified.value, finalOutput entry verified⟩, ?_⟩
    intro r ip ip6 udp udp6 decoded valid
    exact ethlibReference_eq decoded valid
  abi := by
    intro place s t events entry completed
    have verified := (exact_completed entry completed).1
    exact ⟨verified.kept, verified.returned⟩
  memorySafety := by
    intro place s t events entry completed
    obtain ⟨verified, exactTrace⟩ := exact_completed entry completed
    refine ⟨?_, ?_⟩
    · intro e member
      rw [exactTrace] at member
      exact observations_granted entry member
    · intro a outside
      rw [verified.memory]
      exact writeEvents_frame entry (fun _ member => (expected_granted entry member).2) a outside
  termination := by
    intro place s entry
    obtain ⟨t, verified⟩ := run_verified entry
    refine ⟨t, programTrace place s, verified.completed, verified.bounded, ?_, ?_⟩
    · intro o events completed
      exact completed.1.unique verified.completed.1 completed.2 verified.returned
    · intro mid events someSteps
      obtain ⟨tail, h, _⟩ := verified.completed.1.prefix verified.returned someSteps
      have limit := verified.bounded
      rw [h, List.length_append] at limit
      omega
  concurrency := by
    intro place s t events entry completed a b peer mid before after pre _ layout
    obtain ⟨verified, traceExact⟩ := exact_completed entry completed
    exact verified.script.patch_suffix entry a b peer pre (traceExact.symm.trans layout)
  publicTrace := by
    intro left right a b af bf ta tb ea eb publicInput ca cb
    exact ⟨((exact_completed ea ca).2.trans (public_trace_exact publicInput)).trans (exact_completed eb cb).2.symm,
      ca.2.trans (congrArg some publicInput.link |>.trans cb.2.symm)⟩
  disclosure := by
    intro left right a b af bf ta tb ea eb _ publicOutput ca cb
    have va := (exact_completed ea ca).1
    have vb := (exact_completed eb cb).1
    rw [va.value, vb.value, finalOutput ea va, finalOutput eb vb, publicOutput]
    exact ⟨rfl, rfl⟩
  timing := by
    intro cost left right a b af bf ta tb ea eb pub ca cb
    apply congrArg (time cost)
    exact ((exact_completed ea ca).2.trans (public_trace_exact pub)).trans (exact_completed eb cb).2.symm
  effects := by
    intro place s t events entry completed
    obtain ⟨run, exactTrace⟩ := exact_completed entry completed
    refine ⟨run.kept, run.kept.output, run.kept.tags, ?_⟩
    intro e member
    rw [exactTrace] at member
    exact observations_granted entry member

end RISCV64.discv5_enr_endpoint
