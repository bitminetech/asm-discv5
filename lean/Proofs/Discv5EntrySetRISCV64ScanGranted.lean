import Proofs.Discv5EntrySetRISCV64ScanLoopGranted

namespace Discv5.EntrySet.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

theorem granted_scan_from_entry {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    ∃ trace t, Replay base (link s) s trace t ∧ trace.length ≤ 2902 ∧ DataGrants p s trace ∧
      ScanExit p s base (insertionIndex (oldEntries p s) (input p s).key)
        (scan (input p s).key (oldEntries p s)).2 t := by
  obtain ⟨start,u,run,lenStart,grantsStart,head⟩ := granted_initial_head entry
  obtain ⟨rest,t,follow,lenRest,grantsRest,exit⟩ := granted_scan_loop entry head (count p s) (by omega)
  simp only [List.drop_zero,Nat.zero_add] at exit
  rw [scan_index] at exit
  have cap := entry.countBound
  simp [capacity] at cap
  exact ⟨_,t,run.append follow,by simp only [List.length_append]; omega,
    dataGrants_append grantsStart grantsRest,exit⟩

end Discv5.EntrySet.RISCV64
