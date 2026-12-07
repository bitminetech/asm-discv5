import Proofs.Discv5ENREndpointX86_64Contract
import Proofs.Discv5ENREndpointX86_64Concurrency
import Proofs.Discv5ENREndpointEthLib

namespace X86_64.discv5_enr_endpoint

open Discv5.ENREndpoint Discv5.ENREndpoint.X86_64 Discv5.Baseline

theorem equal : Equal requirements where
  reference := by
    intro g s t trace entry completed
    have native := (expected_completed entry completed).1.2.2.2.2
    refine ⟨native, ?_⟩
    intro r ip ip6 udp udp6 decoded valid
    exact (ethlibReference_eq decoded valid).trans (congrArg Except.ok native.symm)
  abi := by
    intro g s t trace entry completed
    have h := (expected_completed entry completed).1
    exact ⟨h.2.2.1, completed.2.1, h.2.2.2.1⟩
  memorySafety := by
    intro g s t trace entry completed
    obtain ⟨run, exactTrace⟩ := expected_completed entry completed
    refine ⟨?_, run.2.1⟩
    intro e member
    rw [exactTrace] at member
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    exact event_granted entry i
  termination := by
    intro g s entry
    obtain ⟨t, run⟩ := verified_run entry
    have bound : (fullTrace s).length ≤ 32 := by
      rw [fullTrace, List.length_map]
      exact expected_bound _
    refine ⟨t, fullTrace s, run.1, bound, ?_, ?_⟩
    · intro u events complete
      exact complete.1.unique run.1.1 complete.2.1 run.1.2.1
    · intro mid events partialRun
      obtain ⟨tail, h, _⟩ := run.1.1.prefix run.1.2.1 partialRun
      rw [h, List.length_append] at bound
      omega
  concurrency := by
    intro g s t events entry execution a b outside mid head tail headRun tailRun order
    have fixed := (expected_completed entry execution).2
    have grants (event : Observation) (member : event ∈ events) : Granted g s event := by
      rw [fixed] at member
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
      exact event_granted entry i
    have headGrants (event : Observation) (member : event ∈ head) : Granted g s event :=
      grants event (by rw [order]; exact List.mem_append_left tail member)
    have tailGrants (event : Observation) (member : event ∈ tail) : Granted g s event :=
      grants event (by rw [order]; exact List.mem_append_right head member)
    exact tailRun.peer entry (headRun.loaded entry entry.loaded headGrants) tailGrants a b outside
      ⟨rfl, fun _ => rfl⟩
  publicTrace := by
    intro ga gb a b af bf ta tb ea eb pub ca cb
    exact ⟨((expected_completed ea ca).2.trans (public_trace pub)).trans (expected_completed eb cb).2.symm,
      ca.2.1.trans (pub.link.trans cb.2.1.symm)⟩
  disclosure := by
    intro ga gb a b af bf ta tb ea eb _ publicResult ca cb
    have h := ((expected_completed ea ca).1.2.2.2.2.trans publicResult).trans
      (expected_completed eb cb).1.2.2.2.2.symm
    exact Prod.mk.inj h
  timing := by
    intro cost ga gb a b af bf ta tb ea eb pub ca cb
    exact congrArg (time cost)
      (((expected_completed ea ca).2.trans (public_trace pub)).trans (expected_completed eb cb).2.symm)
  effects := by
    intro g s t events entry completed
    obtain ⟨run, fixed⟩ := expected_completed entry completed
    refine ⟨run.2.2.1, completed.2.2, ?_⟩
    intro e member
    rw [fixed] at member
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
    exact event_granted entry i

end X86_64.discv5_enr_endpoint
