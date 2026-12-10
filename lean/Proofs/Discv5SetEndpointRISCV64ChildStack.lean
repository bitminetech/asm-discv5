import Proofs.Discv5SetEndpointRISCV64PrologueGrants
import Proofs.Discv5EntrySetRISCV64Spills
import Proofs.Discv5EntrySetRISCV64Restore

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

theorem child_prologue_native_stack {p : Placement} {initial s u : Machine} {base : Address} {n : Nat}
    (parent : Entry p initial base) (ready : Discv5.EntrySet.RISCV64.Entry p s (entrySetPC base))
    (part : NativeRun (link initial) s n u) (bound : n ≤ 14) :
    (n = 0 ∧ u.regs.get? .x2 = s.regs.get? .x2) ∨
      (0 < n ∧ u.regs.get? .x2 = some (Discv5.EntrySet.RISCV64.stack s).base) := by
  by_cases zero : n = 0
  · subst n
    cases part with | done => exact .inl ⟨rfl,rfl⟩
  · have positive : 0 < n := by omega
    obtain ⟨trace,path,count⟩ := Discv5.EntrySet.RISCV64.spills_count ready (n-1) (by omega)
    have sameCount : trace.length = n := by omega
    have native := entry_guarded (entry_away parent) (copy_away parent) path
    rw [sameCount] at native
    have same := native.same_length part
    cases same
    exact .inr ⟨positive,Discv5.Bucket.RISCV64.push_sp p s (entrySetPC base) (n-1)⟩

theorem child_restore_native_stack {p : Placement} {initial s start u : Machine} {base : Address}
    (parent : Entry p initial base) (ready : Discv5.EntrySet.RISCV64.Entry p s (entrySetPC base))
    (frame : Discv5.EntrySet.RISCV64.Frame p s start)
    (atPC : start.regs.get? .PC = some (Discv5.EntrySet.RISCV64.restorePC (entrySetPC base) 0))
    (stackReg : start.regs.get? .x2 = some (Discv5.EntrySet.RISCV64.stack s).base)
    (spilled : Discv5.EntrySet.RISCV64.SpillIntact p s start)
    {n : Nat} (part : NativeRun (link initial) start n u) (fit : n ≤ 13) :
    u.regs.get? .x2 = some (Discv5.EntrySet.RISCV64.stack s).base := by
  obtain ⟨trace,path,count⟩ := Discv5.EntrySet.RISCV64.restore_path_count ready frame atPC stackReg spilled n fit
  have native := entry_guarded (entry_away parent) (copy_away parent) path
  rw [count] at native
  have same := native.same_length part
  cases same
  exact (Discv5.EntrySet.RISCV64.restored_keep s start (entrySetPC base) n .x2 (.inl rfl)).trans stackReg

theorem child_prologue_native_bounded {p : Placement} {initial s u : Machine} {base : Address} {n : Nat}
    (parent : Entry p initial base) (ready : Discv5.EntrySet.RISCV64.Entry p s (entrySetPC base))
    (sp : s.regs.get? .x2 = some (localStack initial).base)
    (part : NativeRun (link initial) s n u) (bound : n ≤ 14) : NativeStackBound initial u := by
  rcases child_prologue_native_stack parent ready part bound with ⟨_,same⟩ | ⟨_,same⟩
  · refine ⟨(localStack initial).base,same.trans sp,?_,?_⟩
    · have geometry := stack_frame_geometry parent; omega
    · have geometry := stack_frame_geometry parent; omega
  · have baseEq := child_stack_base sp
    rw [baseEq] at same
    refine ⟨(stack initial).base,same,Nat.le_refl _,?_⟩
    have geometry := stack_frame_geometry parent; omega

theorem child_restore_native_bounded {p : Placement} {initial s start u : Machine} {base : Address}
    (parent : Entry p initial base) (ready : Discv5.EntrySet.RISCV64.Entry p s (entrySetPC base))
    (initialSP : s.regs.get? .x2 = some (localStack initial).base)
    (frame : Discv5.EntrySet.RISCV64.Frame p s start)
    (atPC : start.regs.get? .PC = some (Discv5.EntrySet.RISCV64.restorePC (entrySetPC base) 0))
    (stackReg : start.regs.get? .x2 = some (Discv5.EntrySet.RISCV64.stack s).base)
    (spilled : Discv5.EntrySet.RISCV64.SpillIntact p s start)
    {n : Nat} (part : NativeRun (link initial) start n u) (fit : n ≤ 13) : NativeStackBound initial u := by
  have same := child_restore_native_stack parent ready frame atPC stackReg spilled part fit
  rw [child_stack_base initialSP] at same
  refine ⟨(stack initial).base,same,Nat.le_refl _,?_⟩
  have geometry := stack_frame_geometry parent; omega

/-- Any checked wrapper cursor lies within the complete nested stack loan. -/
theorem cursor_stack_bounded {p : Placement} {initial current : Machine} {base : Address}
    {i : SiteIndex} (entry : Entry p initial base) (cursor : Cursor p initial base i current) :
    NativeStackBound initial current := by
  refine ⟨(localStack initial).base,cursor.stack,?_,?_⟩
  · have geometry := stack_frame_geometry entry; omega
  · have geometry := stack_frame_geometry entry; omega

/-- Determinism transfers the checked successor cursor to an arbitrary actual
one-retirement native prefix. -/
theorem cursor_successor_native_bounded {p : Placement} {initial current next actual : Machine}
    {base : Address} {i : SiteIndex} {event : Event}
    (entry : Entry p initial base)
    (path : Replay p base (link initial) current [event] next)
    (cursor : Cursor p initial base i next)
    (native : NativeRun (link initial) current 1 actual) : NativeStackBound initial actual := by
  have checked := path.guarded entry
  have same := checked.same_length native
  cases same
  exact cursor_stack_bounded entry cursor

end Discv5.SetEndpoint.RISCV64

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)

/-- Split an actual execution at a specified retirement, without requiring
that either segment has already reached the external return address. -/
theorem NativeRun.splitAt {stop : Address} {s t : Machine} {n : Nat}
    (run : NativeRun stop s n t) (m : Nat) (fit : m ≤ n) :
    ∃ u, NativeRun stop s m u ∧ NativeRun stop u (n-m) t := by
  induction run generalizing m with
  | done =>
    have : m = 0 := by omega
    subst m
    exact ⟨_,.done _,.done _⟩
  | @next before after final count away step rest ih =>
    cases m with
    | zero => exact ⟨before,.done _,by simpa using NativeRun.next away step rest⟩
    | succ m =>
      obtain ⟨u,left,right⟩ := ih m (by omega)
      exact ⟨u,.next away step left,by simpa using right⟩

/-- Stack bounds for all actual prefixes of a concrete execution segment. -/
def NativeSegmentBound (initial start : Machine) (stop : Address) (n : Nat) : Prop :=
  ∀ m u, m ≤ n → NativeRun stop start m u → NativeStackBound initial u

theorem NativeSegmentBound.append {initial s t : Machine} {stop : Address} {n m : Nat}
    (firstRun : NativeRun stop s n t) (first : NativeSegmentBound initial s stop n)
    (second : NativeSegmentBound initial t stop m) : NativeSegmentBound initial s stop (n+m) := by
  intro k u fit actual
  by_cases left : k ≤ n
  · exact first k u left actual
  · obtain ⟨middle,front,suffix⟩ := actual.splitAt n (by omega)
    have same := firstRun.same_length front
    subst middle
    exact second (k-n) u (by omega) suffix

theorem prologue_segment_bounded {p : Discv5.Bucket.RISCV64.Placement} {s : Machine}
    {base : Address} (entry : Entry p s base) : NativeSegmentBound s s (link s) 14 := by
  intro n u fit run
  exact prologue_native_prefix_bounded entry run fit

theorem restore_segment_bounded {p : Discv5.Bucket.RISCV64.Placement} {s start : Machine}
    {base : Address} (entry : Entry p s base) (frame : Frame p s start)
    (atPC : start.regs.get? .PC = some (restorePC base 0))
    (stackReg : start.regs.get? .x2 = some (localStack s).base)
    (spilled : SpillIntact p s start) : NativeSegmentBound s start (link s) 13 := by
  intro n u fit run
  exact restore_native_prefix_bounded entry frame atPC stackReg spilled run fit

theorem copy_segment_bounded {initial start t : Machine} {base stop : Address}
    {trace : List Discv5.Copy.RISCV64.Access}
    (run : Discv5.Copy.RISCV64.Retires base start trace t)
    (bounded : NativeStackBound initial start) : NativeSegmentBound initial start stop trace.length := by
  intro n u fit part
  exact copy_native_prefix_bounded run part fit bounded

theorem store_segment_bounded {initial start t : Machine} {base stop : Address}
    {trace : List Discv5.StoreBE.RISCV64.Access}
    (run : Discv5.StoreBE.RISCV64.Retires base start trace t)
    (bounded : NativeStackBound initial start) : NativeSegmentBound initial start stop trace.length := by
  intro n u fit part
  exact store_native_prefix_bounded run part fit bounded

theorem cursor_step_segment_bounded {p : Discv5.Bucket.RISCV64.Placement}
    {initial current next : Machine} {base : Address} {i j : SiteIndex} {event : Event}
    (entry : Entry p initial base) (before : Cursor p initial base i current)
    (path : Replay p base (link initial) current [event] next)
    (after : Cursor p initial base j next) : NativeSegmentBound initial current (link initial) 1 := by
  intro n u fit run
  have casesN : n = 0 ∨ n = 1 := by omega
  rcases casesN with rfl | rfl
  · cases run with | done => exact cursor_stack_bounded entry before
  · exact cursor_successor_native_bounded entry path after run

theorem child_prologue_segment_bounded {p : Discv5.Bucket.RISCV64.Placement}
    {initial s : Machine} {base : Address} (parent : Entry p initial base)
    (ready : Discv5.EntrySet.RISCV64.Entry p s (entrySetPC base))
    (sp : s.regs.get? .x2 = some (localStack initial).base) :
    NativeSegmentBound initial s (link initial) 14 := by
  intro n u fit run
  exact child_prologue_native_bounded parent ready sp run fit

theorem child_restore_segment_bounded {p : Discv5.Bucket.RISCV64.Placement}
    {initial s start : Machine} {base : Address} (parent : Entry p initial base)
    (ready : Discv5.EntrySet.RISCV64.Entry p s (entrySetPC base))
    (sp : s.regs.get? .x2 = some (localStack initial).base)
    (frame : Discv5.EntrySet.RISCV64.Frame p s start)
    (atPC : start.regs.get? .PC = some (Discv5.EntrySet.RISCV64.restorePC (entrySetPC base) 0))
    (stackReg : start.regs.get? .x2 = some (Discv5.EntrySet.RISCV64.stack s).base)
    (spilled : Discv5.EntrySet.RISCV64.SpillIntact p s start) :
    NativeSegmentBound initial start (link initial) 13 := by
  intro n u fit run
  exact child_restore_native_bounded parent ready sp frame atPC stackReg spilled run fit

end Discv5.SetEndpoint.RISCV64
