import ImportedProofs.Discv5LookupAdvance.X86_64Invariant
namespace Discv5.LookupAdvance.X86_64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

structure Driver (l : Layout) (i : Input) (peers : Peers) (d : SendMessage.Input) (code : Address → Prop) (initial : Cpu) where
  request : ∀ (pos : Nat) (trial : Attempt) (prior : Orders) (u : Cpu),
    RequestStart.X86_64.Driver l (recipient l i peers (byteView initial.mem) d prior pos)
      (requestArgs l i pos trial) (loan l code) u

inductive Event where
  | body (xs : List Access)
  | distances (xs : List Access) (ys : List LookupDistances.X86_64.Access)
  | request (xs : List Access) (ys : List RequestStart.X86_64.Event)
  | done (xs : List Access) (ys : EmitDone.X86_64.Transcript)

def localTrace (initial : Cpu) (l : Layout) (i : Input) : Local → List Access
  | .enter => startTrace initial l i
  | .index => countingTrace initial.rip l
  | .count pos hit => tallyEvents initial.rip l i (slot pos) hit
  | .restart => resetEvents initial.rip l i
  | .inspect pos fresh => inspectEvents initial.rip l i (slot pos) fresh
  | .prepare => tagTrace initial.rip (outer l).base
  | .result pos success => resultEvents initial.rip (candidateArea l i.lookup (slot pos)).base success
  | .defer => delayedTrace initial.rip
  | .advance => askStepTrace initial.rip
  | .finish => finishEvents initial.rip l i
  | .clear => deactivateTrace initial.rip (lookupArea l i.lookup).base
  | .leave => finishTrace initial

inductive Step (c : Driver l i peers d code initial) : LookupAdvance.Op → Cpu → Event → Cpu → Prop where
  | body {s t part xs}
      (path : Replay initial.rip (continuation initial) s xs t)
      (len : xs.length = (localTrace initial l i part).length) :
      Step c (.body part) s (.body xs) t
  | distances {s u t pos xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (lookup_distancesEvents initial.rip (outer l).base).length)
      (child : LookupDistances.X86_64.Completed u t ys) :
      Step c (.distances pos) s (.distances xs ys) t
  | request {s u t pos trial prior xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (request_startEvents initial.rip (outer l).base).length)
      (child : RequestStart.X86_64.Execution (c.request pos trial prior u) ys t) :
      Step c (.request pos trial prior) s (.request xs ys) t
  | done {s u t xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (emit_doneEvents initial.rip (outer l).base (lookupArea l i.lookup).base).length)
      (child : EmitDone.X86_64.Completed u t ys) :
      Step c .done s (.done xs ys) t

def Execution (c : Driver l i peers d code initial) :=
  Chain (Step c) (route i) initial

def Reached (c : Driver l i peers d code initial) :=
  RequestDispatch.Prefix (Step c) (route i) initial

end Discv5.LookupAdvance.X86_64
