import ImportedProofs.Discv5ENRDecode.ARM64CheckDecode

namespace Discv5.ENRDecode.ARM64.Check

open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Secp256k1 Crypto.Secp256k1.Verify.ARM64
open Discv5.IDVerify.Supplier.ARM64
open Curve (after take_span)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

set_option maxRecDepth 24000
set_option maxHeartbeats 4200000

variable {b : BitVec 64} {s t u v : State} {mark : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation}

open Crypto.HMACSHA256.ARM64 (frameEnterEvents)
open Crypto.ARM64.Imported (instructionObservation dataAccesses)

theorem enter_ready (h : Initial b s) :
    ReplayReady mark known ((entrance s).map observationAccesses) ∧
    ∀ e ∈ frameEnterEvents s.pc s.sp 96#64, e ∈ entrance s := by
  rw [entrance,saveCode,frame_event h]
  refine ⟨?_,fun _ he => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ he))⟩
  simp only [List.map_append,replayReady_append]
  exact ⟨⟨⟨keccakReadyNoReads (armFrameEnterNoReads _ _ _),by simp [ReplayReady,observationAccesses]⟩,
    no_reads _ (by decide +kernel)⟩,no_reads _ (by decide +kernel)⟩

theorem closing_ready (h : ReturnFrame b s t)
    (frame : ∀ e ∈ frameEnterEvents s.pc s.sp 96#64, e ∈ es) :
    ReplayReady mark (after known es) ((decodedEvents closing t).map observationAccesses) := by
  rw [closing,caller_return_events h.initial h.kept h.stack h.restored.pc]
  apply keccakReadyWithReads
  intro e member a read _
  rcases List.mem_cons.mp member with rfl | later
  · exact False.elim (List.not_mem_nil read)
  · have stack : t.sp + 832#64 = s.sp - 96#64 := by rw [h.stack]; bv_omega
    rw [stack] at later
    obtain ⟨prior,recorded,wrote⟩ := armFrameReturnReads s.pc _ _ _ _ _ later a read
    exact replayWritten_iff.mpr (.inr ⟨_,List.mem_map_of_mem (frame _ recorded),wrote⟩)

def Publishes (s : State) (es : List InstructionObservation) :=
  ∀ i : Nat, i < 8 → ∃ e ∈ es, s.readReg64 .x3 + BitVec.ofNat 64 i ∈ (observationAccesses e).writes

theorem finish_ready {value} (h : Ready b s t value)
    (frame : ∀ e ∈ frameEnterEvents s.pc s.sp 96#64, e ∈ es) :
    ReplayReady mark (after known es) ((decodedEvents (finish value) t).map observationAccesses) ∧
      (value ≠ none → Publishes s (decodedEvents (finish value) t)) := by
  cases value with
  | none => exact ⟨closing_ready h.1 frame,fun n => (n rfl).elim⟩
  | some value =>
    have store : StoreReady b s t := h.1
    rw [finish,decodedEvents_append,List.map_append,replayReady_append]
    refine ⟨⟨no_reads _ (by decide +kernel),?_⟩,?_⟩
    · have last := closing_ready (known := known) (mark := mark) (es := es ++ decodedEvents publish t)
        store.after (fun e he => List.mem_append_left _ (frame e he))
      unfold after at last
      rw [List.map_append,replayWritten_append] at last
      exact last
    · intro _ i hi
      refine ⟨instructionObservation (.str .X64 .x23 (.Offset .x22 0)) t,
        List.mem_append_left _ List.mem_cons_self,?_⟩
      rw [← store.out]
      simp [observationAccesses,instructionObservation,dataAccesses,evalAddrMode,accessBytes,MemWidth.bytes]
      exact ⟨i,hi,rfl⟩

end Discv5.ENRDecode.ARM64.Check
