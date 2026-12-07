import Models.Discv5RequestMessageRISCV64Contract
import Proofs.Discv5RequestMessageRISCV64Deterministic
import Proofs.Discv5RequestMessageRISCV64Run

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement savedGpr view)

theorem fetched_terminates {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) (store : Equal StoreBE.RISCV64.requirements)
    (uint : Equal RLPUInt.RISCV64.requirements) (finish : Equal MsgFinish.RISCV64.requirements) :
    ∃ t trace, Completed base s t trace ∧ trace.length ≤ 9600 ∧
      (∀ a events, Completed base s a events → a = t ∧ events = trace) ∧
      (∀ a events, Replay base (link s) s events a → events.length ≤ trace.length) := by
  obtain ⟨t, trace, _, run, stop, count, _, _, _, _, _, _⟩ := bounded_ethlib_run entry store uint finish
  exact ⟨t, trace, ⟨run, stop⟩, count,
    fun _ _ other => other.1.end_unique entry other.2 run stop,
    fun _ _ partialRun => run.prefix_bound entry stop partialRun⟩

theorem fetched_reference {p : Placement} {s t : Machine} {base : Address} {trace : List Access}
    (entry : Entry p s base) (store : Equal StoreBE.RISCV64.requirements)
    (uint : Equal RLPUInt.RISCV64.requirements) (finish : Equal MsgFinish.RISCV64.requirements)
    (run : Completed base s t trace) :
    outputAgrees p s t ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
      (∀ i < 13, savedGpr t i = savedGpr s i) ∧ Frame p s t := by
  obtain ⟨expected, observations, bytes, native, returned, _, stack, saved, frame, hex, encoded, _⟩ :=
    bounded_ethlib_run entry store uint finish
  obtain ⟨rfl, _⟩ := run.1.end_unique entry run.2 native returned
  exact ⟨⟨bytes, hex, encoded⟩, stack, saved, frame⟩

theorem output_disclosure {p : Placement} {s t u v : Machine} {base : Address} {left right : List Access}
    (entry : Entry p s base) (other : Entry p u base)
    (store : Equal StoreBE.RISCV64.requirements) (uint : Equal RLPUInt.RISCV64.requirements)
    (finish : Equal MsgFinish.RISCV64.requirements)
    (same : SamePublic p s u) (identifier : requestIdValue p s = requestIdValue p u)
    (a : Completed base s t left) (b : Completed base u v right) :
    ∃ bytes, resultBytes p s = .ok bytes ∧
      Copy.RISCV64.inputBytes (MsgFinish.RISCV64.layout p) t bytes.length (destination s) =
        Copy.RISCV64.inputBytes (MsgFinish.RISCV64.layout p) v bytes.length (destination u) := by
  obtain ⟨⟨bytes, ha, ba⟩, _⟩ := fetched_reference entry store uint finish a
  obtain ⟨⟨otherBytes, hb, bb⟩, _⟩ := fetched_reference other store uint finish b
  have sameResult : resultBytes p s = resultBytes p u := by
    by_cases ping : requestType p s = 1#8
    · have kindA : requestType p s = (1 : BitVec 8) := ping
      have kindB : requestType p u = (1 : BitVec 8) := same.kind.symm.trans kindA
      simp only [resultBytes, reference, message, identifier, same.sequence, kindA, kindB, if_true]
    · simp only [resultBytes, identifier, same.kind, same.sequence, same.distances ping]
  have eq := Except.ok.inj (ha.symm.trans (sameResult.trans hb))
  subst otherBytes
  exact ⟨bytes, ha, ba.trans bb.symm⟩

theorem effects_frame {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s t) :
    t.sailOutput = s.sailOutput ∧ t.tags = s.tags ∧ t.cycleCount = s.cycleCount ∧
    t.choiceState = s.choiceState ∧ (∀ a, inRegion (code base) a →
      (view p t).byteAt a = (view p s).byteAt a) := by
  refine ⟨frame.stable.1.effects, frame.stable.1.tags, frame.stable.1.cycles, frame.stable.1.nondeterminism, ?_⟩
  rintro a ⟨r, member, contains⟩
  exact stable_unchanged entry frame ⟨r, List.mem_append_left _ member, contains⟩

end Discv5.RequestMessage.RISCV64
