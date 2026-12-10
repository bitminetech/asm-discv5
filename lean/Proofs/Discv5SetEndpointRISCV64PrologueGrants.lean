import Proofs.Discv5SetEndpointRISCV64Footprint
import Proofs.Discv5SetEndpointRISCV64StackLeaves

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096

theorem spills_count_granted {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (n : Nat) (fits : n ≤ 13) :
    ∃ trace, Replay p base (link s) s trace (pushState p s base n) ∧ trace.length = n+1 ∧
      ∀ e ∈ trace, EventGranted p s base e := by
  induction n with
  | zero =>
    refine ⟨_,allocate_stack entry,rfl,?_⟩
    intro e member
    simp only [List.mem_singleton] at member
    subst e
    exact caller_granted_register_site entry 0 rfl
  | succ n ih =>
    obtain ⟨trace,run,count,grants⟩ := ih (by omega)
    let index : Fin 13 := ⟨n,by omega⟩
    let event := Event.caller (observe (pushState p s base n) (sitePC base (saveSite index)) (siteAt (saveSite index)))
    have path : Replay p base (link s) (pushState p s base n) [event] (pushState p s base (n+1)) := by
      simpa [event,index,saveSite] using spill_one entry n (by omega)
    refine ⟨trace ++ [event],run.append path,by simp [count],?_⟩
    intro e member
    simp only [List.mem_append,List.mem_singleton] at member
    rcases member with earlier | rfl
    · exact grants e earlier
    · exact caller_save_granted entry index (push_sp p s base n)

theorem restore_count_granted {p : Placement} {s start : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s start)
    (atPC : start.regs.get? .PC = some (restorePC base 0))
    (stackReg : start.regs.get? .x2 = some (localStack s).base) (spilled : SpillIntact p s start)
    (n : Nat) (fits : n ≤ 13) :
    ∃ trace, Replay p base (link s) start trace (restored s start base n) ∧ trace.length = n ∧
      ∀ e ∈ trace, EventGranted p s base e := by
  induction n with
  | zero => exact ⟨[],.done _,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨trace,run,count,grants⟩ := ih (by omega)
    let index : Fin 13 := ⟨n,by omega⟩
    let current := restored s start base n
    let event := Event.caller (observe current (sitePC base (restoreSite index)) (siteAt (restoreSite index)))
    have path : Replay p base (link s) current [event] (restored s start base (n+1)) := by
      simpa only [event,current,index,restoreSite,observation,Nat.add_comm] using restore_one entry frame atPC stackReg spilled n (by omega)
    have sp : current.regs.get? .x2 = some (localStack s).base :=
      (restored_keep s start base n .x2 (.inl rfl)).trans stackReg
    refine ⟨trace ++ [event],run.append path,by simp [count],?_⟩
    intro e member
    simp only [List.mem_append,List.mem_singleton] at member
    rcases member with earlier | rfl
    · exact grants e earlier
    · exact caller_restore_granted entry index sp

theorem restore_native_prefix_stack {p : Placement} {s start u : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s start)
    (atPC : start.regs.get? .PC = some (restorePC base 0))
    (stackReg : start.regs.get? .x2 = some (localStack s).base) (spilled : SpillIntact p s start)
    {n : Nat} (part : NativeRun (link s) start n u) (fit : n ≤ 13) :
    u.regs.get? .x2 = some (localStack s).base := by
  obtain ⟨trace,path,count,grants⟩ := restore_count_granted entry frame atPC stackReg spilled n fit
  have native := path.guarded entry
  rw [count] at native
  have same := native.same_length part
  cases same
  exact (restored_keep s start base n .x2 (.inl rfl)).trans stackReg

theorem spills_no_peer_conflict {p : Placement} {s : Machine} {base peer : Address}
    (entry : Entry p s base) (n : Nat) (fits : n ≤ 13)
    (away : ∀ a, Protected s base a → p.physical a ≠ peer) :
    ∃ trace, Replay p base (link s) s trace (pushState p s base n) ∧ trace.length = n+1 ∧
      ∀ e ∈ trace, ∀ a, EventFootprint e a → p.physical a ≠ peer := by
  obtain ⟨trace,run,count,grants⟩ := spills_count_granted entry n fits
  exact ⟨trace,run,count,granted_trace_no_conflict grants away⟩

theorem prologue_native_prefix_bounded {p : Placement} {s u : Machine} {base : Address} {n : Nat}
    (entry : Entry p s base) (part : NativeRun (link s) s n u) (bound : n ≤ 14) :
    NativeStackBound s u := by
  rcases prologue_native_prefix_stack entry part bound with ⟨_,same⟩ | ⟨_,same⟩
  · refine ⟨stackPointer s,same.trans entry.stackReg,?_,Nat.le_refl _⟩
    have geometry := stack_frame_geometry entry
    omega
  · refine ⟨(localStack s).base,same,?_,?_⟩
    have geometry := stack_frame_geometry entry
    omega
    have geometry := stack_frame_geometry entry
    omega

theorem restore_native_prefix_bounded {p : Placement} {s start u : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s start)
    (atPC : start.regs.get? .PC = some (restorePC base 0))
    (stackReg : start.regs.get? .x2 = some (localStack s).base) (spilled : SpillIntact p s start)
    {n : Nat} (part : NativeRun (link s) start n u) (fit : n ≤ 13) : NativeStackBound s u := by
  refine ⟨(localStack s).base,restore_native_prefix_stack entry frame atPC stackReg spilled part fit,?_,?_⟩
  · have geometry := stack_frame_geometry entry; omega
  · have geometry := stack_frame_geometry entry; omega

theorem copy_native_prefix_bounded {s start t u : Machine} {base stop : Address}
    {trace : List Discv5.Copy.RISCV64.Access} {n : Nat}
    (run : Discv5.Copy.RISCV64.Retires base start trace t)
    (part : NativeRun stop start n u) (fit : n ≤ trace.length)
    (bounded : NativeStackBound s start) : NativeStackBound s u := by
  obtain ⟨sp,known,low,high⟩ := bounded
  exact ⟨sp,(copy_native_prefix_stack run part fit).trans known,low,high⟩

theorem store_native_prefix_bounded {s start t u : Machine} {base stop : Address}
    {trace : List Discv5.StoreBE.RISCV64.Access} {n : Nat}
    (run : Discv5.StoreBE.RISCV64.Retires base start trace t)
    (part : NativeRun stop start n u) (fit : n ≤ trace.length)
    (bounded : NativeStackBound s start) : NativeStackBound s u := by
  obtain ⟨sp,known,low,high⟩ := bounded
  exact ⟨sp,(store_native_prefix_stack run part fit).trans known,low,high⟩

end Discv5.SetEndpoint.RISCV64
