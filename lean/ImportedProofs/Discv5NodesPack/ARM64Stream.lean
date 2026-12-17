import ImportedProofs.Discv5NodesPack.ARM64Begin

namespace Discv5.NodesPack.ARM64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}


open PacketEncode.ARM64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}

abbrev Driver (l : Layout) (code : Address → Prop) (R : Request) (I : Input) :=
  ∀ n, SendMessage.ARM64.Context l (feed I R n) (Reply.loan l (NodesSend.loan l (loan l code)))

abbrev RecordTrace := List Discv5.Model.ResultRecord.ARM64.Observation

inductive Event where
  | body (xs : List Access)
  | inspect (xs : List Access) (callee : RecordTrace) (ys : List Access)
  | send (xs : List Access) (callee : NodesSend.ARM64.Trace)

def localTrace (initial : State) : Local → List Access
  | .enter => (startTrace initial)
  | .beginGroup => beginGroupTrace initial.pc
  | .atEnd => selectTrace initial.pc
  | .count => countTrace initial.pc
  | .repeat => repeatTrace initial.pc
  | .finish => resultTrace initial.pc ++ finishTrace initial

def recordTrace (initial : State) (l : Layout) (index : Nat) :=
  selectTrace initial.pc ++ readTrace initial.pc l.scratch.base (BitVec.ofNat 64 index) ++
    recordEvents initial.pc

def continueTrace (initial : State) (accept : Bool) :=
  limitTrace initial.pc ++ if accept then nextTrace initial.pc else []

def emitTrace (initial : State) :=
  sendEvents initial.pc

inductive Step (c : Driver l code R I) (initial : State) :
    NodesPack.Op → State → Event → State → Prop where
  | body {s t part xs}
      (path : Replay initial.pc (continuation initial) s xs t)
      (len : xs.length = (localTrace initial part).length) :
      Step c initial (.localOps part) s (.body xs) t
  | inspect {s u v t j rec accept xs ys zs}
      (path : Replay initial.pc (continuation initial) s xs u)
      (pre : xs.length = (recordTrace initial l j).length)
      (record : Discv5.Requirements.ResultRecord.ARM64.Completed u v ys)
      (tail : Replay initial.pc (continuation initial) v zs t)
      (post : zs.length = (continueTrace initial accept).length) :
      Step c initial (.read j rec accept) s (.inspect xs ys zs) t
  | send {s u t n g xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (emitTrace initial).length)
      (child : NodesSend.ARM64.Execution (c n) u ys t) :
      Step c initial (.emit n g) s (.send xs ys) t

def Execution (c : Driver l code R I) (initial : State) (flag : Word) :=
  Chain (Step c initial) (script flag R) initial

def Reached (c : Driver l code R I) (initial : State) (flag : Word) :=
  NodesPack.Prefix (Step c initial) (script flag R) initial

end Discv5.NodesPack.ARM64
