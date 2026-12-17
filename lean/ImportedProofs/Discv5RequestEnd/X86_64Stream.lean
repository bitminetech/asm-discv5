import ImportedProofs.Discv5RequestEnd.X86_64RemovePost
namespace Discv5.RequestEnd.X86_64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

structure Driver (l : Layout) (i : Input) (book : LookupAdvance.Peers) (d : SendMessage.Input) (code : Address → Prop) (initial : Cpu) where
  advance : ∀ (a : Option Nat) (u : Cpu),
    LookupAdvance.X86_64.Driver l (nextLookup i a) book d (borrow l code) u

inductive Event where
  | body (xs : List Access)
  | find (xs : List Access) (ys : List NodeFind.X86_64.Access)
  | remove (xs : List Access) (ys : List Model.NodeRemove.X86_64.Observation)
  | search (xs : List Access) (ys : List CandidateFind.X86_64.Access)
  | advance (xs : List Access) (ys : List LookupAdvance.X86_64.Event)

def localTrace (initial : Cpu) (l : Layout) (i : Input) : Local → List Access
  | .enter => startTrace initial i
  | .dispatch => checkPeerTrace initial.rip
  | .check => node_findResultTrace initial.rip
  | .capture n => captureTrace initial.rip (peerBase i n)
  | .good n => goodTrace initial.rip (peerBase i n)
  | .bad n => recordedTrace initial.rip (peerBase i n) l.scratch.base ++ dismissalTrace initial.rip (peerBase i n) (i.peers n)
  | .removed => [event initial.rip 38]
  | .lookup => lookupTrace initial.rip
  | .locate => inspectTrace initial.rip l i
  | .found => candidate_findResultTrace initial.rip
  | .respond n => selectTrace initial.rip ++ answerTrace initial.rip (Reference.CandidateFind.slotAddress i.lookupBase n)
  | .leave => finishTrace initial

inductive Step (c : Driver l i book d code initial) : RequestEnd.Op → Cpu → Event → Cpu → Prop where
  | body {s t part xs}
      (path : Replay initial.rip (continuation initial) s xs t)
      (len : xs.length = (localTrace initial l i part).length) :
      Step c (.body part) s (.body xs) t
  | find {s u t xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (node_findEvents initial.rip (top l)).length)
      (child : NodeFind.X86_64.Completed u t ys) :
      Step c .find s (.find xs ys) t
  | remove {s u t n xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (node_removeEvents initial.rip (top l)).length)
      (child : Requirements.NodeRemove.X86_64.Completed u t ys) :
      Step c (.remove n) s (.remove xs ys) t
  | search {s u t xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (candidate_findEvents initial.rip (top l)).length)
      (child : CandidateFind.X86_64.Completed u t ys) :
      Step c .search s (.search xs ys) t
  | advance {s u t a xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (lookup_advanceEvents initial.rip (top l)).length)
      (child : LookupAdvance.X86_64.Execution (c.advance a u) ys t) :
      Step c (.advance a) s (.advance xs ys) t

def Execution (c : Driver l i book d code initial) := Chain (Step c) (route i) initial

def Reached (c : Driver l i book d code initial) := RequestDispatch.Prefix (Step c) (route i) initial

end Discv5.RequestEnd.X86_64
