import ImportedProofs.Discv5RequestEnd.RISCV64RemovePost
noncomputable section

namespace Discv5.RequestEnd.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

structure Driver (p : Placement) (base : Address) (l : Layout) (i : Input) (book : LookupAdvance.Peers) (d : SendMessage.Input) (code : Address → Prop) (initial : Machine) where
  advance : ∀ (a : Option Nat) (u : Machine),
    LookupAdvance.RISCV64.Driver p (childPC base .lookup_advance) l (nextLookup i a) book d (borrow l code) u

inductive Event where
  | body (xs : List Access)
  | find (xs : List Access) (ys : List NodeFind.RISCV64.Access)
  | remove (xs : List Access) (ys : List Model.NodeRemove.RISCV64.Observation)
  | search (xs : List Access) (ys : List CandidateFind.RISCV64.Event)
  | advance (xs : List Access) (ys : List LookupAdvance.RISCV64.Event)

def localTrace (base : Address) (initial : Machine) (l : Layout) (i : Input) : Local → List Access
  | .enter => startTrace base initial i
  | .dispatch => checkPeerTrace base
  | .check => node_findResultTrace base
  | .capture n => captureTrace base (peerBase i n)
  | .good n => goodTrace base (peerBase i n)
  | .bad n => recordedTrace base (peerBase i n) l.scratch.base ++ dismissalTrace base (peerBase i n) (i.peers n)
  | .removed => [mark base 44]
  | .lookup => lookupTrace base
  | .locate => inspectTrace base l i
  | .found => candidate_findResultTrace base
  | .respond n => selectTrace base i.success ++ answerTrace base (Reference.CandidateFind.slotAddress i.lookupBase n)
  | .leave => exitTrace initial base

inductive Step (c : Driver p base l i book d code initial) : RequestEnd.Op → Machine → Event → Machine → Prop where
  | body {s t part xs}
      (path : BodyReplay base (link initial) s xs t)
      (len : xs.length = (localTrace base initial l i part).length) :
      Step c (.body part) s (.body xs) t
  | find {s u t xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (node_findEvents base).length)
      (child : NodeFind.RISCV64.Completed (childPC base .node_find) u t ys) :
      Step c .find s (.find xs ys) t
  | remove {s u t n xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (node_removeEvents base).length)
      (child : Requirements.NodeRemove.RISCV64.Completed u t ys) :
      Step c (.remove n) s (.remove xs ys) t
  | search {s u t xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (candidate_findEvents base).length)
      (child : CandidateFind.RISCV64.Completed (childPC base .candidate_find) u t ys) :
      Step c .search s (.search xs ys) t
  | advance {s u t a xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (lookup_advanceEvents base).length)
      (child : LookupAdvance.RISCV64.Execution (c.advance a u) ys t) :
      Step c (.advance a) s (.advance xs ys) t

def Execution (c : Driver p base l i book d code initial) := Chain (Step c) (route i) initial

def Reached (c : Driver p base l i book d code initial) := RequestDispatch.Prefix (Step c) (route i) initial

end Discv5.RequestEnd.RISCV64
