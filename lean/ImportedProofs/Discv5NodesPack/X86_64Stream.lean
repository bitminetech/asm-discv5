import ImportedProofs.Discv5NodesPack.X86_64Begin

namespace Discv5.NodesPack.X86_64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}


open PacketEncode.X86_64 (fixedRegs)

variable {n k : Nat} {j : Site} {R : Request} {I : Input}

abbrev Driver (l : Layout) (code : Address → Prop) (R : Request) (I : Input) :=
  ∀ n, SendMessage.X86_64.Context l (feed I R n) (Reply.loan l (NodesSend.loan l (loan l code)))

abbrev RecordTrace := List Discv5.Model.ResultRecord.X86_64.Observation

inductive Event where
  | body (xs : List Access)
  | inspect (xs : List Access) (callee : RecordTrace) (ys : List Access)
  | send (xs : List Access) (callee : NodesSend.X86_64.Trace)

def localTrace (initial : Cpu) : Local → List Access
  | .enter => (startTrace initial)
  | .beginGroup => beginGroupTrace initial.rip (stack initial).base
  | .atEnd => selectTrace initial.rip
  | .count => countTrace initial.rip
  | .repeat => repeatTrace initial.rip
  | .finish => resultTrace initial.rip ++ finishTrace initial

def recordTrace (initial : Cpu) (l : Layout) (index : Nat) :=
  selectTrace initial.rip ++ readTrace initial.rip l.scratch.base (BitVec.ofNat 64 index) ++
    recordEvents initial.rip (stack initial).base

def continueTrace (initial : Cpu) (accept : Bool) :=
  limitTrace initial.rip (stack initial).base ++ if accept then nextTrace initial.rip (stack initial).base else []

def emitTrace (initial : Cpu) :=
  sendSetupTrace initial.rip (stack initial).base ++ sendEvents initial.rip (stack initial).base

inductive Step (c : Driver l code R I) (initial : Cpu) :
    NodesPack.Op → Cpu → Event → Cpu → Prop where
  | body {s t part xs}
      (path : Replay initial.rip (continuation initial) s xs t)
      (len : xs.length = (localTrace initial part).length) :
      Step c initial (.localOps part) s (.body xs) t
  | inspect {s u v t j rec accept xs ys zs}
      (path : Replay initial.rip (continuation initial) s xs u)
      (pre : xs.length = (recordTrace initial l j).length)
      (record : Discv5.Requirements.ResultRecord.X86_64.Completed u v ys)
      (tail : Replay initial.rip (continuation initial) v zs t)
      (post : zs.length = (continueTrace initial accept).length) :
      Step c initial (.read j rec accept) s (.inspect xs ys zs) t
  | send {s u t n g xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (emitTrace initial).length)
      (child : NodesSend.X86_64.Execution (c n) u ys t) :
      Step c initial (.emit n g) s (.send xs ys) t

def Execution (c : Driver l code R I) (initial : Cpu) (flag : Word) :=
  Chain (Step c initial) (script flag R) initial

def Reached (c : Driver l code R I) (initial : Cpu) (flag : Word) :=
  NodesPack.Prefix (Step c initial) (script flag R) initial

end Discv5.NodesPack.X86_64
