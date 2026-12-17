import ImportedProofs.Discv5LookupStart.RISCV64Prepared
noncomputable section

namespace Discv5.LookupStart.RISCV64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

structure Driver (p : Placement) (base : Address) (l : Layout) (i : Input) (book : Directory) (d : SendMessage.Input) (code : Address → Prop) (initial : Machine) where
  advance : ∀ (k : Fin 4) (u : Machine),
    LookupAdvance.RISCV64.Driver p (childPC base .lookup_advance) l (lookup i k) (recipients i book d) d (borrow l code) u

inductive Event where
  | body (xs : List Access)
  | done (xs : List Access) (ys : EmitDone.RISCV64.Transcript)
  | clear (xs : List Access) (ys : List Zero.RISCV64.Access)
  | copy (xs : List Access) (ys : List Copy.RISCV64.Access)
  | insert (xs : List Access) (ys : List CandidateInsert.RISCV64.Access)
  | advance (xs : List Access) (ys : List LookupAdvance.RISCV64.Event)

def localTrace (base : Address) (initial : Machine) (l : Layout) : Local → List Access
  | .enter => startTrace base initial l
  | .inspect n => activeTrace base (pointer l n)
  | .advance => advanceTrace base
  | .full => [mark base 30]
  | .activate k => activateTrace base (lookupArea l k).base ++ nodesTrace base l.scratch.base
  | .member n => markerTrace base (memberArea l n).base
  | .step => stepTrace base
  | .leave => exitTrace initial base

inductive Step (c : Driver p base l i book d code initial) : LookupStart.Op → Machine → Event → Machine → Prop where
  | body {s t part xs}
      (path : BodyReplay base (link initial) s xs t)
      (len : xs.length = (localTrace base initial l part).length) :
      Step c (.body part) s (.body xs) t
  | done {s u t xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (emit_doneEvents base).length)
      (child : EmitDone.RISCV64.Completed (childPC base .emit_done) u t ys) :
      Step c .done s (.done xs ys) t
  | clear {s u t k xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (zeroEvents base).length)
      (child : Zero.RISCV64.Completed (childPC base .zero) u t ys) :
      Step c (.clear k) s (.clear xs ys) t
  | copy {s u t k xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (copyEvents base).length)
      (child : Copy.RISCV64.Call (childPC base .copy) u t ys) :
      Step c (.copy k) s (.copy xs ys) t
  | insert {s u t k n xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (candidate_insertEvents base).length)
      (child : CandidateInsert.RISCV64.Completed (childPC base .candidate_insert) u t ys) :
      Step c (.insert k n) s (.insert xs ys) t
  | advance {s u t k xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (lookup_advanceEvents base).length)
      (child : LookupAdvance.RISCV64.Execution (c.advance k u) ys t) :
      Step c (.advance k) s (.advance xs ys) t

def Execution (c : Driver p base l i book d code initial) := Chain (Step c) (route i) initial

def Reached (c : Driver p base l i book d code initial) := RequestDispatch.Prefix (Step c) (route i) initial

end Discv5.LookupStart.RISCV64
