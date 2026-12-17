import ImportedProofs.Discv5LookupStart.X86_64Prepared
namespace Discv5.LookupStart.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

structure Driver (l : Layout) (i : Input) (book : Directory) (d : SendMessage.Input) (code : Address → Prop) (initial : Cpu) where
  advance : ∀ (k : Fin 4) (u : Cpu),
    LookupAdvance.X86_64.Driver l (lookup i k) (recipients i book d) d (borrow l code) u

inductive Event where
  | body (xs : List Access)
  | done (xs : List Access) (ys : EmitDone.X86_64.Transcript)
  | clear (xs : List Access) (ys : List Zero.X86_64.Observation)
  | copy (xs : List Access) (ys : List Copy.X86_64.Observation)
  | insert (xs : List Access) (ys : List CandidateInsert.X86_64.Access)
  | advance (xs : List Access) (ys : List LookupAdvance.X86_64.Event)

def localTrace (initial : Cpu) (l : Layout) : Local → List Access
  | .enter => startTrace initial l
  | .inspect n => activeTrace initial.rip (pointer l n)
  | .advance => advanceTrace initial.rip
  | .full => [event initial.rip 21]
  | .activate k => activateTrace initial.rip (lookupArea l k).base ++ nodesTrace initial.rip l.scratch.base
  | .member n => markerTrace initial.rip (memberArea l n).base
  | .step => stepTrace initial.rip
  | .leave => finishTrace initial

inductive Step (c : Driver l i book d code initial) : LookupStart.Op → Cpu → Event → Cpu → Prop where
  | body {s t part xs}
      (path : Replay initial.rip (continuation initial) s xs t)
      (len : xs.length = (localTrace initial l part).length) :
      Step c (.body part) s (.body xs) t
  | done {s u t xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (emit_doneEvents initial.rip (top l)).length)
      (child : EmitDone.X86_64.Completed u t ys) :
      Step c .done s (.done xs ys) t
  | clear {s u t k xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (zeroEvents initial.rip (top l)).length)
      (child : Zero.X86_64.Completed u t ys) :
      Step c (.clear k) s (.clear xs ys) t
  | copy {s u t k xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (copyEvents initial.rip (top l)).length)
      (child : Copy.X86_64.Completed u t ys) :
      Step c (.copy k) s (.copy xs ys) t
  | insert {s u t k n xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (candidate_insertEvents initial.rip (top l)).length)
      (child : CandidateInsert.X86_64.Completed u t ys) :
      Step c (.insert k n) s (.insert xs ys) t
  | advance {s u t k xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (lookup_advanceEvents initial.rip (top l)).length)
      (child : LookupAdvance.X86_64.Execution (c.advance k u) ys t) :
      Step c (.advance k) s (.advance xs ys) t

def Execution (c : Driver l i book d code initial) := Chain (Step c) (route i) initial

def Reached (c : Driver l i book d code initial) := RequestDispatch.Prefix (Step c) (route i) initial

end Discv5.LookupStart.X86_64
