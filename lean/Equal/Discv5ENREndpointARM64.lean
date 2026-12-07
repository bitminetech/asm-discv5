import Proofs.Discv5ENREndpointARM64Concurrency
import Proofs.Discv5ENREndpointEthLib

namespace ARM64.discv5_enr_endpoint

open Arm64 Discv5.ENREndpoint Discv5.ENREndpoint.ARM64 Discv5.Baseline

theorem equal : Equal requirements := by
  constructor
  · intro s t trace entry finished
    have native := (expected_completed entry finished).1.2.2.2
    refine ⟨native, ?_⟩
    intro r ip ip6 udp udp6 decoded valid
    exact (ethlibReference_eq decoded valid).trans (congrArg Except.ok native.symm)
  · intro s t trace entry finished
    exact ⟨(expected_completed entry finished).1.2.2.1, finished.2.1⟩
  · intro s t trace entry finished
    obtain ⟨run, rfl⟩ := expected_completed entry finished
    refine ⟨?_, fun a denied => run.2.1.1 a
      (fun member => denied (within_region (output s) entry.outputValid member)), run.2.1.2⟩
    intro event member
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    exact event_granted entry i
  · intro s entry
    obtain ⟨t, run⟩ := verified_run entry
    have returned := run.1.2.1
    refine ⟨t, fullTrace s, run.1, ?_, run.1.1.native, ?_, ?_⟩
    · simp only [fullTrace, List.length_map]
      exact expected_bound _
    · intro other events completed
      exact completed.1.unique run.1.1 completed.2.1 returned
    · intro other executed atReturn
      exact native_first_unique run.1.1 returned executed atReturn
  · intro s t events entry complete peer byte outCode outInput outOutput mid head tail prefixRun suffix order
    obtain ⟨_, fixed⟩ := expected_completed entry complete
    apply suffix.peer peer byte
    intro event member
    have eventInTrace : event ∈ fullTrace s := fixed ▸ (order.symm ▸ List.mem_append.mpr (Or.inr member))
    obtain ⟨i, _, same⟩ := List.mem_map.mp eventInTrace
    have allowed := same ▸ event_granted entry i
    refine ⟨allowed.1, ?_, ?_, ?_⟩
    · intro k fit eq
      exact outCode (eq ▸ (allowed.2.1 k fit).1)
    · intro p w touched k fit eq
      exact outInput (eq ▸ (allowed.2.2.1 p w touched).1 k fit)
    · intro p w touched k fit eq
      exact outOutput (eq ▸ (allowed.2.2.2 p w touched).1 k fit)
  · intro a b af bf ta tb ea eb pub ca cb
    exact ⟨(expected_completed ea ca).2.trans ((public_trace pub).trans (expected_completed eb cb).2.symm),
      ca.2.1.trans (pub.link.trans cb.2.1.symm)⟩
  · intro a b af bf ta tb ea eb pub same ca cb
    have result := (expected_completed ea ca).1.2.2.2.trans (same.trans (expected_completed eb cb).1.2.2.2.symm)
    exact Prod.mk.inj result
  · intro cost a b af bf ta tb ea eb pub ca cb
    rw [(expected_completed ea ca).2, (expected_completed eb cb).2, public_trace pub]
  · intro s t events entry finished
    obtain ⟨run, trace⟩ := expected_completed entry finished
    refine ⟨run.2.2.1, ?_⟩
    intro event member
    rw [trace] at member
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    exact (event_granted entry i).1

end ARM64.discv5_enr_endpoint
