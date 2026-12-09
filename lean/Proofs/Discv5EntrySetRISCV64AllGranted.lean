import Proofs.Discv5EntrySetRISCV64ShiftGranted
import Proofs.Discv5EntrySetRISCV64FailureGranted
import Proofs.Discv5EntrySetRISCV64ScanGranted
import Proofs.Discv5EntrySetRISCV64TraceCode
import Proofs.Discv5EntrySetRISCV64TraceUnique
import Requirements.Discv5EntrySetRISCV64

namespace Discv5.EntrySet.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

theorem exists_data_granted {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (checked : Equal Discv5.Copy.RISCV64.requirements) :
    ∃ trace t, Completed base s t trace ∧ DataGrants p s trace := by
  obtain ⟨first,u,run,_,firstGranted,exit⟩ := granted_scan_from_entry entry
  by_cases same : (scan (input p s).key (oldEntries p s)).2 = true
  · have fit : insertionIndex (oldEntries p s) (input p s).key < 16 := by
      have h := chosen_found same
      have bound := entry.countBound
      simp [capacity] at bound
      omega
    obtain ⟨last,t,tail,frame,pc,result,sp,saved,grants⟩ :=
      success_from_exit_granted entry checked exit fit (chosen_bound p s) (by simp [same])
    exact ⟨_,t,⟨run.append tail,pc⟩,dataGrants_append firstGranted grants⟩
  · have missing : (scan (input p s).key (oldEntries p s)).2 = false := by
      cases h : (scan (input p s).key (oldEntries p s)).2 <;> simp_all
    by_cases room : count p s < capacity
    · have fit : insertionIndex (oldEntries p s) (input p s).key < 16 := by
        have h := chosen_bound p s
        simp [capacity] at room
        omega
      obtain ⟨last,t,tail,frame,pc,result,sp,saved,grants⟩ :=
        success_from_exit_granted entry checked exit fit (chosen_bound p s) (by intro _; exact room)
      exact ⟨_,t,⟨run.append tail,pc⟩,dataGrants_append firstGranted grants⟩
    · have full : count p s = capacity := by have h := entry.countBound; omega
      have falseExit : ScanExit p s base (insertionIndex (oldEntries p s) (input p s).key) false u := by
        simpa [missing] using exit
      obtain ⟨last,t,tail,_,grants,frame,pc,result,sp,saved,rollback⟩ := granted_full_path entry falseExit full
      exact ⟨_,t,⟨run.append tail,pc⟩,dataGrants_append firstGranted grants⟩

theorem all_data_granted {p : Placement} {s t : Machine} {base : Address} {trace : List Access}
    (entry : Entry p s base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (completed : Completed base s t trace) : DataGrants p s trace := by
  obtain ⟨other,u,run,grants⟩ := exists_data_granted entry checked
  obtain ⟨same,_⟩ := replay_trace_unique entry run.1 run.2 completed.1 completed.2
  simpa [same] using grants


theorem granted {p : Placement} {s t : Machine} {base : Address} {trace : List Access}
    (entry : Entry p s base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (completed : Completed base s t trace) : ∀ e ∈ trace, Granted p s base e := by
  intro e member
  obtain ⟨reads,writes⟩ := all_data_granted entry checked completed e member
  refine ⟨replay_fetch_granted entry completed.1 e member,?_,?_⟩
  · intro a n hit i fit
    obtain ⟨readable,allowed⟩ := reads a n hit i fit
    exact ⟨readable,allowed,(entry.platform.readGrant _ readable).2⟩
  · intro a n hit i fit
    obtain ⟨writable,allowed⟩ := writes a n hit i fit
    exact ⟨writable,allowed,(entry.platform.writeGrant _ writable).2⟩

theorem footprint_protected {p : Placement} {s t : Machine} {base : Address} {trace : List Access}
    (entry : Entry p s base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (completed : Completed base s t trace) {a : Address} (foot : Footprint trace a) : Protected s base a := by
  obtain ⟨e,member,fetch | read | write⟩ := foot
  · obtain ⟨g,seen,i,fit,rfl⟩ := fetch
    exact .inl ((granted entry checked completed e member).1 g seen i fit).1
  · obtain ⟨addr,n,hit,i,fit,rfl⟩ := read
    exact .inr (.inl ((granted entry checked completed e member).2.1 addr n hit i fit).1)
  · obtain ⟨addr,n,hit,i,fit,rfl⟩ := write
    exact .inr (.inr ((granted entry checked completed e member).2.2 addr n hit i fit).1)


theorem memory_safety {p : Placement} {s t : Machine} {base : Address} {trace : List Access}
    (entry : Entry p s base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (completed : Completed base s t trace) :
    (∀ e ∈ trace, Granted p s base e) ∧ RAMFrame p.ordinary s t ∧ OutsideWrites p s t := by
  exact ⟨granted entry checked completed, (abi_effects entry checked completed).2.2⟩

theorem concurrency_footprint {p : Placement} {s t : Machine} {base : Address} {trace : List Access}
    (entry : Entry p s base) (checked : Equal Discv5.Copy.RISCV64.requirements)
    (completed : Completed base s t trace) (phys : Address)
    (hit : ∃ a, Footprint trace a ∧ p.physical a = phys) :
    ∃ a, Protected s base a ∧ p.physical a = phys := by
  obtain ⟨a,foot,equal⟩ := hit
  exact ⟨a,footprint_protected entry checked completed foot,equal⟩

end Discv5.EntrySet.RISCV64
