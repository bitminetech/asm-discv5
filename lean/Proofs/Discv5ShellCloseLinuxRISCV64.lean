import Proofs.Discv5ShellCloseLinuxRISCV64Facts

namespace Discv5.ShellClose.LinuxRISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.ShellClose.Linux
open Discv5.ShellNow.LinuxRISCV64 (sp)

theorem prove : Equal requirements where
  reference := by
    intro place owned table c s t events entry done
    obtain ⟨rfl, status, _, memory⟩ := complete entry done
    exact ⟨status, slot_closed entry memory, table_match entry⟩
  abi := by
    intro place owned table c s t events entry done
    have kept := (complete entry done).2.2.1.1
    refine ⟨done.2, ?_, kept⟩
    unfold sp
    rw [kept.registers .x2 rfl]
  memorySafety := by
    intro place owned table c s t events entry done
    obtain ⟨rfl, _, _, memory⟩ := complete entry done
    exact ⟨all_granted entry, result_frame entry memory⟩
  termination := by
    intro place owned table c s entry
    obtain ⟨u, tracked, stop, _⟩ := execute c entry
    have canonical := tracked.replay
    refine ⟨u, trace place s, ⟨canonical, stop⟩, trace_bound place s, ?_, ?_⟩
    · intro v events other
      exact other.1.unique canonical other.2 stop
    · intro mid events head
      obtain ⟨tail, h, _⟩ := canonical.prefix stop head
      have size := trace_bound place s
      rw [h, List.length_append] at size
      omega
  concurrency := by
    intro place owned table c s mid t before after entry head tail stop
    obtain ⟨u, tracked, stopU, _⟩ := execute c entry
    obtain ⟨suffix, ordered, trackedBefore, trackedAfter⟩ := tracked.cut stopU head
    obtain ⟨rfl, rfl⟩ := tail.unique trackedAfter.replay stop stopU
    exact ⟨fun a byte permit => ⟨trackedBefore.commute a byte permit, trackedAfter.commute a byte permit⟩,
      fun fd value => descriptor_prefix entry ordered.symm c fd value⟩
  publicTrace := by
    intro place peer owned other table otherTable c d s u t v events trace entry peerEntry same done ran
    rw [(complete entry done).1, (complete peerEntry ran).1, trace_public same]
  disclosure := by
    intro place peer owned other table otherTable c d s u t v events trace entry peerEntry _ done ran
    rw [(complete entry done).2.1, (complete peerEntry ran).2.1]
  timing := by
    intro cost place peer owned other table otherTable c d s u t v events trace entry peerEntry same done ran
    rw [(complete entry done).1, (complete peerEntry ran).1, trace_public same]
  effects := by
    intro place owned table c s t events entry done
    obtain ⟨rfl, _, stable, _⟩ := complete entry done
    exact ⟨⟨table_trace entry, table_match entry, stable.1⟩, delivered entry c⟩

end Discv5.ShellClose.LinuxRISCV64
