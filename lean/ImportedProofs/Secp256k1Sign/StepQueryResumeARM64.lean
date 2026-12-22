import ImportedProofs.Secp256k1Sign.StepSavedHandlerARM64
import ImportedProofs.Secp256k1Sign.StepQueryHostARM64

namespace Discv5.LookupStart.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

open Discv5.Step.ARM64 (Entered HandlerFrame unread saved_handler)

variable {buf : OnDatagram.Buffers} {size count : Nat} {mode : Step.ARM64.LinkLayout}
  {origin : Address} {target : Vector UInt8 32} {caller : State}
  {c : Driver l i book d code (Step.ARM64.invoke mode origin (.lookup target) caller)}

variable {P : BitVec 64 → Prop}

theorem Boundary.step (h : Boundary c)
    (entered : Entered mode origin buf (.lookup target) size (Step.ARM64.invoke mode origin (.lookup target) caller))
    (retained : ∀ a, unread P caller count a → code a) :
    ∃ es out, Execution c es out ∧ Settlement c es out ∧ RaceFree c es out ∧
      HandlerFrame P origin (.lookup target) caller out count := by
  obtain ⟨es,out,run⟩ := h.env.complete.1
  have safe := race_free h run
  have ret := (h.env.complete.2 _ _ run).2.1
  refine ⟨es,out,run,settled h run,safe,?_⟩
  refine saved_handler entered ret.pc ret.sp ret.running ret.saved ?_
  intro a ha
  exact safe.text _ (retained a ha)

end Discv5.LookupStart.ARM64
