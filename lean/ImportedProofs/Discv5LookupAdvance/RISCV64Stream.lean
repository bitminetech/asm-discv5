import ImportedProofs.Discv5LookupAdvance.RISCV64Invariant
noncomputable section

namespace Discv5.LookupAdvance.RISCV64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

structure Driver (p : Placement) (base : Address) (l : Layout) (i : Input) (peers : Peers) (d : SendMessage.Input) (code : Address → Prop) (initial : Machine) where
  request : ∀ (pos : Nat) (trial : Attempt) (prior : Orders) (u : Machine),
    RequestStart.RISCV64.Driver p (childPC base .request_start) l (recipient l i peers (ramView p initial) d prior pos)
      (requestArgs l i pos trial) (loan l code) u

inductive Event where
  | body (xs : List Access)
  | distances (xs : List Access) (ys : LookupDistances.RISCV64.Transcript)
  | request (xs : List Access) (ys : List RequestStart.RISCV64.Event)
  | done (xs : List Access) (ys : EmitDone.RISCV64.Transcript)

def localTrace (base : Address) (initial : Machine) (l : Layout) (i : Input) : Local → List Access
  | .enter => startTrace base initial l i
  | .index => countingTrace base l
  | .count pos hit => tallyEvents base l i (slot pos) hit
  | .restart => resetEvents base l i
  | .inspect pos fresh => inspectEvents base l i (slot pos) fresh
  | .prepare => tagTrace base
  | .result pos success => resultEvents base (candidateArea l i.lookup (slot pos)).base success
  | .defer => delayedTrace base
  | .advance => askStepTrace base
  | .finish => finishEvents base l i
  | .clear => deactivateTrace base (lookupArea l i.lookup).base
  | .leave => exitTrace initial base

inductive Step (c : Driver p base l i peers d code initial) : LookupAdvance.Op → Machine → Event → Machine → Prop where
  | body {s t part xs}
      (path : BodyReplay base (link initial) s xs t)
      (len : xs.length = (localTrace base initial l i part).length) :
      Step c (.body part) s (.body xs) t
  | distances {s u t pos xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (lookup_distancesEvents base).length)
      (child : LookupDistances.RISCV64.Completed (childPC base .lookup_distances) u t ys) :
      Step c (.distances pos) s (.distances xs ys) t
  | request {s u t pos trial prior xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (request_startEvents base).length)
      (child : RequestStart.RISCV64.Execution (base := (childPC base .request_start)) (c.request pos trial prior u) ys t) :
      Step c (.request pos trial prior) s (.request xs ys) t
  | done {s u t xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (emit_doneEvents base (lookupArea l i.lookup).base).length)
      (child : EmitDone.RISCV64.Completed (childPC base .emit_done) u t ys) :
      Step c .done s (.done xs ys) t

def Execution (c : Driver p base l i peers d code initial) :=
  Chain (Step c) (route i) initial

def Reached (c : Driver p base l i peers d code initial) :=
  RequestDispatch.Prefix (Step c) (route i) initial

end Discv5.LookupAdvance.RISCV64
