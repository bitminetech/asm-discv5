import Proofs.Discv5ShellSockaddrRISCV64LinuxTyped
import Proofs.Discv5ShellSockaddrRISCV64LinuxConcurrency
import Proofs.Discv5ShellSockaddrRISCV64LinuxObservations

namespace RISCV64.Linux.discv5_shell_sockaddr

open Discv5.ShellSockaddr Discv5.ShellSockaddr.RISCV64.Linux Discv5.Baseline

private theorem bytes_equal {a b : Layout} (same : a.bytes = b.bytes) (i : Nat) (inside : i < 32) :
    a.byte i = b.byte i := by
  have h := congrArg (fun xs : List UInt8 => xs[i]?) same
  apply Option.some.inj
  simpa only [Layout.bytes, List.getElem?_map, List.getElem?_range inside, Option.map_some] using h

theorem equal : Equal requirements where
  reference := by
    intro place s t events entry completed
    have checked := (exact_completed entry completed).1
    exact ⟨fun _ laidOut => typed_reference entry checked laidOut, malformed_reference entry checked⟩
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
    intro left right a b af bf ta tb e f ea eb pub typedA typedB payloadEq ca cb
    have va := (exact_completed ea ca).1
    have vb := (exact_completed eb cb).1
    refine ⟨?_, ?_⟩
    · rw [va.value, vb.value, pub.family, pub.tag]
    · intro i inside
      rw [(typed_reference ea va typedA).2 i inside, (typed_reference eb vb typedB).2 i inside, bytes_equal payloadEq i inside]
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

end RISCV64.Linux.discv5_shell_sockaddr
