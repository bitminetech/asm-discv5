import Proofs.Discv5MsgFinishRISCV64Grants
import Proofs.Discv5MsgFinishRISCV64Reference

namespace Discv5.MsgFinish.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement savedGpr)

set_option maxRecDepth 14000

def fullTrace (base : Address) (s : Machine) (headerTrace : List RLPHeader.RISCV64.Access) : List Access :=
  prepareTrace base s ++ (event base 33 :: headerTrace.map headerAccess) ++
    [event base 34, event base 35, event base 36, event base 37] ++
    (event base 38 :: (canonicalCopyTrace base s).map copyAccess) ++ countTrace base s ++ exitTrace s base

structure Execution (p : Placement) (s t : Machine) (base : Address) (trace : List Access) : Prop where
  completed : Completed base s t trace
  stack : t.regs.get? .x2 = s.regs.get? .x2
  registers : ∀ i < 13, savedGpr t i = savedGpr s i
  frame : Frame p s t
  memory : t.mem = (outputMemory p s).mem
  granted : ∀ e ∈ trace, Granted p s base e
  bounded : trace.length ≤ 9200
  headerRun : ∃ u v events, HeaderReady p s u base ∧
    RLPHeader.RISCV64.Entry (headerLayout p) (headerChild base u) (headerTarget base) ∧
    RLPHeader.RISCV64.Completed (headerLayout p) (headerTarget base) (headerChild base u) v events ∧
    trace = fullTrace base s events

theorem complete_call (head : CheckedHeader) (copy : CheckedCopy) {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) :
    ∃ t trace, Execution p s t base trace := by
  obtain ⟨a, before, ready⟩ := prepare entry
  obtain ⟨b, headEvents, headEntry, headDone, headPath, headResult, headBound⟩ := call_header head entry ready
  obtain ⟨c, copyArgs, copyReady⟩ := prepare_copy entry headResult
  obtain ⟨d, copyEntry, copyDone, copyPath, copyResult⟩ := call_copy copy entry copyReady
  obtain ⟨e, count, final, memory⟩ := set_count entry copyResult
  obtain ⟨t, tail, frame, ret, _, stack, saved, preservedMem⟩ :=
    exit_msg_finish entry final.frame final.pc final.stack final.memory
  have native := (((((before.raw.append headPath).append copyArgs.raw).append copyPath).append count.raw).append tail.raw)
  refine ⟨t, fullTrace base s headEvents, ⟨⟨native, ret⟩, stack, saved, frame, preservedMem.trans memory, ?_, ?_,
    ⟨a, b, headEvents, ready, headEntry, headDone, rfl⟩⟩⟩
  · intro ev seen
    simp only [fullTrace, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with (((((begin | callA | inHeader) | args) | callB | inCopy) | counted) | exit)
    · exact prepare_granted entry begin
    · subst ev
      exact pure_event entry 33 rfl rfl
    · obtain ⟨e, evSeen, rfl⟩ := List.mem_map.mp inHeader
      exact header_granted head entry ready headEntry headDone evSeen
    · rcases args with rfl | rfl | rfl | rfl
      · exact pure_event entry 34 rfl rfl
      · exact pure_event entry 35 rfl rfl
      · exact pure_event entry 36 rfl rfl
      · exact pure_event entry 37 rfl rfl
    · subst ev
      exact pure_event entry 38 rfl rfl
    · obtain ⟨e, evSeen, rfl⟩ := List.mem_map.mp inCopy
      exact copy_granted copy entry copyReady copyEntry copyDone evSeen
    · exact count_granted entry counted
    · exact restore_granted entry exit
  · have count := (copy.termination (layout p) (copyTarget base) (copyChild base c) copyEntry).2.1 d _ copyDone
    have len := (copy_regs copyReady).2.2.1
    change (canonicalCopyTrace base s).length =
      7 * (((copyChild base c).regs.get? .x12).getD 0).toNat + 2 at count
    rw [len] at count
    simp only [Option.getD_some] at count
    have fit := entry.lengthFits.2
    have pLen : (prepareTrace base s).length = 33 := rfl
    have eLen : (exitTrace s base).length = 15 := rfl
    simp only [fullTrace, List.length_append, List.length_cons, List.length_nil, List.length_map,
      countTrace, pLen, eLen, count]
    unfold capacity at fit
    omega

theorem execution_of_completed (head : CheckedHeader) (copy : CheckedCopy)
    {p : Placement} {s t : Machine} {base : Address} {trace : List Access}
    (entry : Entry p s base) (completed : Completed base s t trace) :
    Execution p s t base trace := by
  obtain ⟨other, observations, native⟩ := complete_call head copy entry
  obtain ⟨rfl, rfl⟩ := completed.1.unique entry native.completed.1 completed.2 native.completed.2
  exact native

end Discv5.MsgFinish.RISCV64
