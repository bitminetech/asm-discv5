import Proofs.Discv5LocalRecordRISCV64Result
import Proofs.Discv5LocalRecordRISCV64Deterministic

namespace Discv5.LocalRecord.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement Access savedGpr)

set_option Elab.async false
set_option maxRecDepth 7000

def invokeTrace (s : Machine) (base : Address) : List Access := headerTrace s base ++ argumentsTrace base

def successTail (s : Machine) (base : Address) : List Access := event base 30 :: returnTrace s base

structure Execution (p : Placement) (s t : Machine) (base : Address) : Prop where
  frame : Frame p s t
  pc : t.regs.get? .PC = some (link s)
  sp : t.regs.get? .x2 = s.regs.get? .x2
  saved : ∀ i < 13, savedGpr t i = savedGpr s i
  result : Result p s t

def TraceShape (p : Placement) (s : Machine) (base : Address) (trace : Transcript) : Prop :=
  if Fits p s then
    trace.before = capacityTrace p s base ++ invokeTrace s base ∧
    trace.after = successTail s base ∧
    CopyReady p s (copyStart p s base) base ∧
    ∃ t, Discv5.Copy.RISCV64.Call (copyPC base) (copyStart p s base) t trace.copy
  else
    trace.before = capacityTrace p s base ++ returnTrace s base ∧ trace.copy = [] ∧ trace.after = []

private theorem return_execution {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s (returned s u base))
    (result : Result p s (returned s u base)) : Execution p s (returned s u base) base := by
  refine ⟨frame, read_put _ _ _, ?_, fun i hi => returned_saved entry i hi, result⟩
  unfold returned released
  rw [read_put_other _ .PC .x2 _ (by decide), read_put_other _ .nextPC .x2 _ (by decide),
    read_put_other _ .PC .x2 _ (by decide), read_put, entry.stackReg]

private theorem capacity_length (p : Placement) (s : Machine) (base : Address) :
    (capacityTrace p s base).length ≤ 23 := by
  have len : (prepareTrace s base).length = 19 := rfl
  unfold capacityTrace
  split <;> simp only [List.length_append, List.length_cons, List.length_nil, len] <;> decide

private theorem count_bound {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) : originSize p s ≤ 300 := by
  have limit : recordCapacity = 300 := by decide
  exact limit ▸ entry.countFits

set_option maxHeartbeats 2300000 in
theorem run {p : Placement} {s : Machine} {base : Address} (copy : CheckedCopy) (entry : Entry p s base) :
    ∃ t trace, Completed base s t trace ∧ trace.length ≤ 2150 ∧ Execution p s t base ∧ TraceShape p s base trace := by
  have bodyBound := capacity_length p s base
  by_cases fits : Fits p s
  · obtain ⟨before, cursor⟩ := enough_room entry fits
    obtain ⟨header, withHeader⟩ := output_header entry fits cursor
    obtain ⟨args, ready⟩ := copy_arguments entry fits cursor withHeader
    obtain ⟨u, trace, called, len, copied⟩ := copy_run copy entry fits cursor
    obtain ⟨set, returnReady⟩ := success_status entry copied
    obtain ⟨finish, frame⟩ := return_path entry returnReady
    have alive : (returned s (successStatus base u) base).regs.get? .PC = some (link s) := read_put _ _ _
    have done := Completed.copied (before.append (header.append args)) ready.pc
      (copy_region_arguments ready).2.2 called (set.append finish) alive
    refine ⟨_, _, done, ?_, return_execution entry frame (copied_result entry fits cursor copied), ?_⟩
    · have h₁ : (headerTrace s base ++ argumentsTrace base).length = 7 := rfl
      have h₂ : ([event base 30] ++ returnTrace s base).length = 16 := rfl
      have cap := count_bound entry
      change ((capacityTrace p s base ++ (headerTrace s base ++ argumentsTrace base)) ++
        ([event base 30] ++ returnTrace s base)).length + trace.length ≤ 2150
      rw [List.length_append, List.length_append, h₁, h₂, len]
      omega
    · rw [TraceShape, if_pos fits]
      exact ⟨rfl, rfl, ready, u, called⟩
  · obtain ⟨before, cursor⟩ := too_short entry fits
    have returnReady : ReturnReady p s (shortReturn p s base) base :=
      ⟨cursor.pc, cursor.stack, cursor.frame, fun a _ => congrArg (fun m => m[(p.physical a).toNat]?) cursor.memory⟩
    obtain ⟨finish, frame⟩ := return_path entry returnReady
    have alive : (returned s (shortReturn p s base) base).regs.get? .PC = some (link s) := read_put _ _ _
    refine ⟨_, _, Completed.short (before.append finish) alive, ?_,
      return_execution entry frame (short_result entry fits cursor), ?_⟩
    · have len : (returnTrace s base).length = 15 := rfl
      simp only [Transcript.length, Transcript.body, List.length_append, len, List.length_nil]
      omega
    · rw [TraceShape, if_neg fits]
      exact ⟨rfl, rfl, rfl⟩

theorem execution_facts {p : Placement} {s t : Machine} {base : Address} {trace : Transcript}
    (copy : CheckedCopy) (entry : Entry p s base) (done : Completed base s t trace) :
    Execution p s t base ∧ TraceShape p s base trace := by
  obtain ⟨_, _, canonical, _, state, shape⟩ := run copy entry
  obtain ⟨rfl, rfl⟩ := done.unique entry canonical
  exact ⟨state, shape⟩

end Discv5.LocalRecord.RISCV64
