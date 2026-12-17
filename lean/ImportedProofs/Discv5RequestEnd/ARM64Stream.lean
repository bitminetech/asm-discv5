import ImportedProofs.Discv5RequestEnd.ARM64RemovePost
namespace Discv5.RequestEnd.ARM64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

structure Driver (l : Layout) (i : Input) (book : LookupAdvance.Peers) (d : SendMessage.Input) (code : Address → Prop) (initial : State) where
  advance : ∀ (a : Option Nat) (u : State),
    LookupAdvance.ARM64.Driver l (nextLookup i a) book d (borrow l code) u

inductive Event where
  | body (xs : List Access)
  | find (xs : List Access) (ys : List NodeFind.ARM64.Access)
  | remove (xs : List Access) (ys : List Model.NodeRemove.ARM64.Observation)
  | search (xs : List Access) (ys : List CandidateFind.ARM64.Access)
  | advance (xs : List Access) (ys : List LookupAdvance.ARM64.Event)

def localTrace (initial : State) (l : Layout) (i : Input) : Local → List Access
  | .enter => startTrace initial i
  | .dispatch => checkPeerTrace initial.pc
  | .check => node_findResultTrace initial.pc
  | .capture n => captureTrace initial.pc (peerBase i n)
  | .good n => goodTrace initial.pc (peerBase i n)
  | .bad n => recordedTrace initial.pc (peerBase i n) l.scratch.base ++ dismissalTrace initial.pc (peerBase i n) (i.peers n)
  | .removed => [mark initial.pc 37]
  | .lookup => lookupTrace initial.pc
  | .locate => inspectTrace initial.pc l i
  | .found => candidate_findResultTrace initial.pc
  | .respond n => selectTrace initial.pc ++ answerTrace initial.pc (Reference.CandidateFind.slotAddress i.lookupBase n)
  | .leave => finishTrace initial

inductive Step (c : Driver l i book d code initial) : RequestEnd.Op → State → Event → State → Prop where
  | body {s t part xs}
      (path : Replay initial.pc (continuation initial) s xs t)
      (len : xs.length = (localTrace initial l i part).length) :
      Step c (.body part) s (.body xs) t
  | find {s u t xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (node_findEvents initial.pc).length)
      (child : NodeFind.ARM64.Completed u t ys) :
      Step c .find s (.find xs ys) t
  | remove {s u t n xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (node_removeEvents initial.pc).length)
      (child : Requirements.NodeRemove.ARM64.Completed u t ys) :
      Step c (.remove n) s (.remove xs ys) t
  | search {s u t xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (candidate_findEvents initial.pc).length)
      (child : CandidateFind.ARM64.Completed u t ys) :
      Step c .search s (.search xs ys) t
  | advance {s u t a xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (lookup_advanceEvents initial.pc).length)
      (child : LookupAdvance.ARM64.Execution (c.advance a u) ys t) :
      Step c (.advance a) s (.advance xs ys) t

def Execution (c : Driver l i book d code initial) := Chain (Step c) (route i) initial

def Reached (c : Driver l i book d code initial) := RequestDispatch.Prefix (Step c) (route i) initial

end Discv5.RequestEnd.ARM64
