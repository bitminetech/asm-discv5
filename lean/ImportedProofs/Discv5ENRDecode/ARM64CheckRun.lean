import ImportedProofs.Discv5ENRDecode.ARM64CheckReturn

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

attribute [local irreducible] initialKey request framed tested expected entrance runDecoded decodedEvents liftStart

theorem execute (z : Site b s) (tab : Table s.mem b) (d : Data mark known b s) :
    ∃ u ev, VerifyPath b s ev u ∧ ReplayReady mark known (ev.map observationAccesses) ∧
      (expected s ≠ none → Publishes s ev) := by
  have h := z.ready tab
  obtain ⟨entry,frame⟩ := enter_ready (mark := mark) (known := known) h.toLaunch.initial
  obtain ⟨t,front,l,ok,wrote⟩ := decode h.toDecodeStart (d.later (entrance s))
  have c := h.cross l
  let test := decodedEvents keyGate t
  let start := entrance s ++ front ++ test
  have ready : ReplayReady mark known (start.map observationAccesses) := by
    simp only [start,List.map_append,replayReady_append]
    exact ⟨⟨entry,ok⟩,no_reads _ (by decide +kernel)⟩
  have key : LiftX.lift (initialKey s) ≠ none →
      availableSpan mark (after known start) (localSP s + 0#64) 96 := by
    intro good
    unfold after start
    rw [List.map_append,replayWritten_append,List.map_append,replayWritten_append]
    exact availableSpan_after (wrote good) _
  obtain ⟨u,body,dec,run⟩ := decision z c (d.later start) key
  obtain ⟨last,pub⟩ := finish_ready (mark := mark) (known := known) (es := start ++ body)
    (c.ready dec).1 (fun e he =>
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (frame e he))))
  refine ⟨_,_,.done h l dec,?_,?_⟩
  · rw [List.map_append,replayReady_append]
    refine ⟨?_,last⟩
    rw [List.map_append,replayReady_append]
    exact ⟨ready,run⟩
  · intro good i hi
    obtain ⟨e,he,w⟩ := pub good i hi
    exact ⟨e,List.mem_append_right _ he,w⟩

end Discv5.ENRDecode.ARM64.Check
