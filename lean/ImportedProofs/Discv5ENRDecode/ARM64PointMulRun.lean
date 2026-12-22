import ImportedProofs.Discv5ENRDecode.ARM64PointMulStart

namespace Discv5.ENRDecode.ARM64.PointMul

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.Secp256k1.PointMul Crypto.Secp256k1.PointMul.ARM64
open Curve (after take_span)

set_option maxRecDepth 20000
set_option maxHeartbeats 4500000

variable {b : BitVec 64} {s t u : State} {mark : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation}

open Crypto.HMACSHA256.ARM64 (frameEnterEvents)

theorem run (c : Invocation b s) {p : Point} (started : Started b s (enteredLoop s) p)
    (tr : FullTranscript b s es) (data : Input mark known b s) :
    ReplayReady mark known (es.map observationAccesses) ∧
    availableSpan mark (after known es) (s.readReg64 .x2) 96 := by
  obtain ⟨mid,_,events,_,body,regs,_,_,rfl,rfl,rfl⟩ := tr.phases
  obtain ⟨start,input,spills⟩ := start_access c started data
  obtain ⟨ready,out⟩ := loop body input
  let front := entryEvents s ++ events
  let stores := decodedEvents copyResult mid
  have acc : availableSpan mark (after known front) mid.sp 96 := by
    unfold after front
    rw [List.map_append,replayWritten_append]
    exact out.acc
  have stable : StablePointCopyRegister .x19 := .inr ⟨19,rfl,rfl⟩
  obtain ⟨store,wrote⟩ := pointCopy96Ready mid .x19 .sp 0 0 stable (.inl rfl)
    (by decide) (by decide) mark (after known front) (by simpa using acc)
  have dst : mid.readReg64 .x19 = s.readReg64 .x2 := regs.output.trans started.output
  rw [dst,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at wrote
  have path : ReplayReady mark known ((front ++ stores).map observationAccesses) ∧
      availableSpan mark (after known (front ++ stores)) (s.readReg64 .x2) 96 := by
    unfold after
    rw [List.map_append,replayReady_append,replayWritten_append]
    refine ⟨⟨?_,store⟩,fun i fit _ => wrote i fit⟩
    rw [List.map_append,replayReady_append]
    exact ⟨start,ready⟩
  unfold after
  rw [List.map_append,replayReady_append,replayWritten_append]
  refine ⟨⟨path.1,?_⟩,availableSpan_after path.2 _⟩
  apply keccakReadyWithReads
  intro e mem a read _
  rcases List.mem_cons.mp mem with rfl | rest
  · exact False.elim (List.not_mem_nil read)
  · have sp : s.sp - 384#64 + 288#64 = s.sp - 96#64 := by bv_omega
    rw [sp] at rest
    obtain ⟨earlier,m,w⟩ := armFrameReturnReads s.pc _ _ _ _ _ rest a read
    exact replayWritten_iff.mpr (.inr ⟨_,List.mem_map_of_mem
      (List.mem_append_left _ (List.mem_append_left _ (spills earlier m))),w⟩)

end Discv5.ENRDecode.ARM64.PointMul
