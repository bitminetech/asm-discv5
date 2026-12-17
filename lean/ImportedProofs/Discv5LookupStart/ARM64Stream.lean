import ImportedProofs.Discv5LookupStart.ARM64Prepared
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

structure Driver (l : Layout) (i : Input) (book : Directory) (d : SendMessage.Input) (code : Address → Prop) (initial : State) where
  advance : ∀ (k : Fin 4) (u : State),
    LookupAdvance.ARM64.Driver l (lookup i k) (recipients i book d) d (borrow l code) u

inductive Event where
  | body (xs : List Access)
  | done (xs : List Access) (ys : EmitDone.ARM64.Transcript)
  | clear (xs : List Access) (ys : List Zero.ARM64.Observation)
  | copy (xs : List Access) (ys : List Copy.ARM64.Observation)
  | insert (xs : List Access) (ys : List CandidateInsert.ARM64.Access)
  | advance (xs : List Access) (ys : List LookupAdvance.ARM64.Event)

def localTrace (initial : State) (l : Layout) : Local → List Access
  | .enter => startTrace initial l
  | .inspect n => activeTrace initial.pc (pointer l n)
  | .advance => advanceTrace initial.pc
  | .full => [mark initial.pc 25]
  | .activate k => activateTrace initial.pc (lookupArea l k).base ++ nodesTrace initial.pc l.scratch.base
  | .member n => markerTrace initial.pc (memberArea l n).base
  | .step => stepTrace initial.pc
  | .leave => finishTrace initial

inductive Step (c : Driver l i book d code initial) : LookupStart.Op → State → Event → State → Prop where
  | body {s t part xs}
      (path : Replay initial.pc (continuation initial) s xs t)
      (len : xs.length = (localTrace initial l part).length) :
      Step c (.body part) s (.body xs) t
  | done {s u t xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (emit_doneEvents initial.pc).length)
      (child : EmitDone.ARM64.Completed u t ys) :
      Step c .done s (.done xs ys) t
  | clear {s u t k xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (zeroEvents initial.pc).length)
      (child : Zero.ARM64.Completed u t ys) :
      Step c (.clear k) s (.clear xs ys) t
  | copy {s u t k xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (copyEvents initial.pc).length)
      (child : Copy.ARM64.Completed u t ys) :
      Step c (.copy k) s (.copy xs ys) t
  | insert {s u t k n xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (candidate_insertEvents initial.pc).length)
      (child : CandidateInsert.ARM64.Completed u t ys) :
      Step c (.insert k n) s (.insert xs ys) t
  | advance {s u t k xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (lookup_advanceEvents initial.pc).length)
      (child : LookupAdvance.ARM64.Execution (c.advance k u) ys t) :
      Step c (.advance k) s (.advance xs ys) t

def Execution (c : Driver l i book d code initial) := Chain (Step c) (route i) initial

def Reached (c : Driver l i book d code initial) := RequestDispatch.Prefix (Step c) (route i) initial

end Discv5.LookupStart.ARM64
