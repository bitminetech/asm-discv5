import ImportedProofs.Discv5ENRDecode.ARM64PointAddBody
import ImportedProofs.Discv5ENRDecode.ARM64PointBuffers

namespace Discv5.ENRDecode.ARM64.PointAdd

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.Secp256k1.PointAdd Crypto.Secp256k1.PointAdd.ARM64
open Curve (after take_span)

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

variable {b : BitVec 64} {s t u : State} {mark : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation}

open Crypto.Poly1305.ARM64 (callerEnter)
open Crypto.HMACSHA256.ARM64 (frameEnterEvents)

theorem compute (p : Phases b s t es)
    (copied : availableSpan mark known (openFrame s).sp 192)
    (coef : availableSpan mark known (b + 0xcf0#64) 32)
    (pool : availableSpan mark known (b + 0xbe0#64) 40) :
    ReplayReady mark known ((es ++ decodedEvents copyResult t).map observationAccesses) ∧
    availableSpan mark (after known (es ++ decodedEvents copyResult t)) (s.readReg64 .x2) 96 := by
  have checked : readsInitialized inputs ((List.finRange 33).map operation) = true := by
    decide +kernel
  have start (j : Slot) (member : j ∈ inputs) : Has mark known (copiedState s) j := by
    unfold Has argumentAddress
    rw [p.input.stack,p.input.coefficient,p.opening.coefficient]
    simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact take_span copied 0 32 (by decide)
    · exact take_span copied 32 32 (by decide)
    · exact take_span copied 64 32 (by decide)
    · exact take_span copied 96 32 (by decide)
    · exact take_span copied 128 32 (by decide)
    · exact take_span copied 160 32 (by decide)
    · exact coef
  obtain ⟨ok,ready⟩ := walk p.arithmetic checked start
    (by rw [p.input.modulus,p.opening.modulus]; exact pool)
  obtain ⟨path,bytes⟩ := PointBuffers.result t
    (mark := mark) (known := after known es)
    (ready 6 (by decide)) (ready 7 (by decide)) (ready 8 (by decide))
  rw [(call_sequence_frame p.arithmetic).2.1,p.input.output,p.opening.output] at bytes
  unfold after
  rw [List.map_append,replayReady_append,replayWritten_append]
  exact ⟨⟨ok,path⟩,bytes⟩

theorem run (c : Invocation b s) (tr : Transcript b s es)
    (x : availableSpan mark known (s.readReg64 .x0) 96)
    (y : availableSpan mark known (s.readReg64 .x1) 96)
    (coef : availableSpan mark known (b + 0xcf0#64) 32)
    (pool : availableSpan mark known (b + 0xbe0#64) 40) :
    ReplayReady mark known (es.map observationAccesses) ∧
    availableSpan mark (after known es) (s.readReg64 .x2) 96 := by
  obtain ⟨t,events,p,rfl⟩ := tr
  let openEvents := decodedEvents (callerEnter 448 ++ setup) s
  let load := decodedEvents copyInput (openFrame s)
  let body := events ++ decodedEvents copyResult t
  let front := openEvents ++ load
  let last := exitEvents (b + 920#64) (s.sp - 544#64) (s.readReg64 .lr)
  have entry : ReplayReady mark known (openEvents.map observationAccesses) ∧
      ∀ e ∈ frameEnterEvents s.pc s.sp 96#64, e ∈ openEvents :=
    pointFrameEntryReady (setup := [Crypto.Poly1305.ARM64.subImm .sp .sp 448] ++ setup)
      c.aligned c.saveAligned (writable_save c) (by decide +kernel) mark known
  have inputsReady : ReplayReady mark (after known openEvents) (load.map observationAccesses) ∧
      availableSpan mark (after (after known openEvents) load) (openFrame s).sp 192 :=
    PointBuffers.both (openFrame s) (mark := mark) (known := after known openEvents)
      (by rw [p.opening.input]; exact availableSpan_after x _)
      (by rw [p.opening.second]; exact availableSpan_after y _)
  have read : ReplayReady mark known (front.map observationAccesses) ∧
      availableSpan mark (after known front) (openFrame s).sp 192 := by
    unfold after front
    rw [List.map_append,replayReady_append,replayWritten_append]
    exact ⟨⟨entry.1,inputsReady.1⟩,inputsReady.2⟩
  obtain ⟨arithmetic,writes⟩ := compute p read.2 (availableSpan_after coef _) (availableSpan_after pool _)
  have exit : ReplayReady mark (after known (front ++ body)) (last.map observationAccesses) := by
    apply keccakReadyWithReads
    intro e mem a h _
    rcases List.mem_cons.mp mem with rfl | rest
    · exact False.elim (List.not_mem_nil h)
    · have sp : s.sp - 544#64 + 448#64 = s.sp - 96#64 := by bv_omega
      rw [sp] at rest
      obtain ⟨earlier,m,w⟩ := armFrameReturnReads s.pc _ _ _ _ _ rest a h
      exact replayWritten_iff.mpr (.inr ⟨_,List.mem_map_of_mem
        (List.mem_append_left _ (List.mem_append_left _ (entry.2 earlier m))),w⟩)
  rw [List.append_assoc (openEvents ++ load) events (decodedEvents copyResult t)]
  unfold after
  rw [List.map_append,replayReady_append,replayWritten_append]
  refine ⟨⟨?_,exit⟩,availableSpan_after ?_ _⟩
  · rw [List.map_append,replayReady_append]
    exact ⟨read.1,arithmetic⟩
  · rw [List.map_append,replayWritten_append]
    exact writes

end Discv5.ENRDecode.ARM64.PointAdd
