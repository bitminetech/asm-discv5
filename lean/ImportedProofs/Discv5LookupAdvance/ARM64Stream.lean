import ImportedProofs.Discv5LookupAdvance.ARM64Invariant
namespace Discv5.LookupAdvance.ARM64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

structure Driver (l : Layout) (i : Input) (peers : Peers) (d : SendMessage.Input) (code : Address → Prop) (initial : State) where
  request : ∀ (pos : Nat) (trial : Attempt) (prior : Orders) (u : State),
    RequestStart.ARM64.Driver l (recipient l i peers initial.mem d prior pos)
      (requestArgs l i pos trial) (loan l code) u

inductive Event where
  | body (xs : List Access)
  | distances (xs : List Access) (ys : List LookupDistances.ARM64.Access)
  | request (xs : List Access) (ys : List RequestStart.ARM64.Event)
  | done (xs : List Access) (ys : EmitDone.ARM64.Transcript)

def localTrace (initial : State) (l : Layout) (i : Input) : Local → List Access
  | .enter => startTrace initial l i
  | .index => countingTrace initial.pc l
  | .count pos hit => tallyEvents initial.pc l i (slot pos) hit
  | .restart => resetEvents initial.pc l i
  | .inspect pos fresh => inspectEvents initial.pc l i (slot pos) fresh
  | .prepare => tagTrace initial.pc
  | .result pos success => resultEvents initial.pc (candidateArea l i.lookup (slot pos)).base success
  | .defer => delayedTrace initial.pc
  | .advance => askStepTrace initial.pc
  | .finish => finishEvents initial.pc l i
  | .clear => deactivateTrace initial.pc (lookupArea l i.lookup).base
  | .leave => finishTrace initial

inductive Step (c : Driver l i peers d code initial) : LookupAdvance.Op → State → Event → State → Prop where
  | body {s t part xs}
      (path : Replay initial.pc (continuation initial) s xs t)
      (len : xs.length = (localTrace initial l i part).length) :
      Step c (.body part) s (.body xs) t
  | distances {s u t pos xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (lookup_distancesEvents initial.pc).length)
      (child : LookupDistances.ARM64.Completed u t ys) :
      Step c (.distances pos) s (.distances xs ys) t
  | request {s u t pos trial prior xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (request_startEvents initial.pc).length)
      (child : RequestStart.ARM64.Execution (c.request pos trial prior u) ys t) :
      Step c (.request pos trial prior) s (.request xs ys) t
  | done {s u t xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (emit_doneEvents initial.pc (lookupArea l i.lookup).base).length)
      (child : EmitDone.ARM64.Completed u t ys) :
      Step c .done s (.done xs ys) t

def Execution (c : Driver l i peers d code initial) :=
  Chain (Step c) (route i) initial

def Reached (c : Driver l i peers d code initial) :=
  RequestDispatch.Prefix (Step c) (route i) initial

end Discv5.LookupAdvance.ARM64
