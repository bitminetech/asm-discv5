import Proofs.Discv5SetEndpointRISCV64CallerWords

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)

private def InFrame (delta : Int) : Prop := delta = 0 ∨ delta = -128 ∨ delta = -240

private theorem stack_motion_prefix {base : Address} {trace : List Event}
    (canonical : CanonicalStackMotions base trace) (n : Nat) :
    InFrame (traceStackDelta base (trace.take n)) := by
  let head := (trace.take n).filterMap (stackMotion base)
  let tail := (trace.drop n).filterMap (stackMotion base)
  have split : trace.filterMap (stackMotion base) = head ++ tail := by
    change _ = (trace.take n).filterMap _ ++ (trace.drop n).filterMap _
    rw [← List.filterMap_append,List.take_append_drop]
  have headTake : (trace.filterMap (stackMotion base)).take head.length = head := by
    rw [split,List.take_append,List.take_length,Nat.sub_self,List.take_zero,List.append_nil]
  change InFrame head.sum
  rw [← headTake]
  have check {motions : List Int} (all : ∀ i : Fin (motions.length + 1), InFrame (motions.take i).sum)
      (number : Nat) : InFrame (motions.take number).sum := by
    by_cases le : number ≤ motions.length
    · exact all ⟨number,by omega⟩
    · rw [List.take_of_length_le (by omega : motions.length ≤ number),← List.take_length (l := motions)]
      exact all ⟨motions.length,by omega⟩
  rcases canonical with case0 | case1 | case2
  · rw [case0]
    exact check (by unfold InFrame; decide +kernel) _
  · rw [case1]
    exact check (by unfold InFrame; decide +kernel) _
  · rw [case2]
    exact check (by unfold InFrame; decide +kernel) _

theorem completed_native_stack_bound {p : Placement} {s t u : Machine} {base : Address}
    {trace : List Event} {n : Nat} (entry : Entry p s base) (done : Completed p base s t trace)
    (part : NativeRun (link s) s n u) : NativeStackBound s u := by
  obtain ⟨alignment,motions⟩ := completed_word_alignment_and_motion entry done
  have guarded := done.1.guarded entry
  have fit := guarded.prefix_bound part done.2
  have segment := (done.1.stackSegment entry (.refl _ _) (completed_count_and_grants entry done).2 alignment).1
  have sp := segment n u fit part
  have geometry := stack_frame_geometry entry
  have motion := stack_motion_prefix motions n
  unfold InFrame at motion
  rcases motion with zero | near | deep
  · rw [zero,entry.stackReg] at sp
    have value : u.regs.get? .x2 = some (stackPointer s) := by simpa [stackDifference] using sp
    exact ⟨_,value,by omega,Nat.le_refl _⟩
  · rw [near,entry.stackReg] at sp
    have value : u.regs.get? .x2 = some (localStack s).base := by
      simpa only [stackDifference,Option.map_some,Option.getD_some,localStack,BitVec.sub_eq_add_neg] using sp
    exact ⟨_,value,by omega,by omega⟩
  · rw [deep,entry.stackReg] at sp
    have value : u.regs.get? .x2 = some (stack s).base := by
      simpa only [stackDifference,Option.map_some,Option.getD_some,stack,BitVec.sub_eq_add_neg] using sp
    exact ⟨_,value,Nat.le_refl _,by omega⟩

end Discv5.SetEndpoint.RISCV64
