import ImportedProofs.Discv5RequestsResend.X86_64Return
namespace Discv5.RequestsResend.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

abbrev Driver (l : Layout) (i : Input) (a : Fin 32) (code : Address → Prop) (initial : Cpu) :=
  ∀ j : Fin 32, SendMessage.X86_64.Context (selectSlot l j) ((issue l (byteView initial.mem) a i j).input) (Reply.loan l code)

inductive Event where
  | body (xs : List Access)
  | node (xs : List Access) (ys : List (Fin 14))
  | endpoint (xs : List Access) (ys : List (Fin 14))
  | message (xs : List Access) (ys : List RequestMessage.X86_64.Access)
  | send (xs : List Access) (ys : List SendMessage.X86_64.Event)
  | nonce (xs : List Access) (ys : List Copy.X86_64.Observation)

def localTrace (initial : Cpu) (l : Layout) : Local → List Access
  | .enter => (startTrace initial l)
  | .advance => advanceTrace initial.rip
  | .self => selfTrace initial.rip
  | .test j => markerTrace initial.rip (record l j.val).base
  | .nodeResult => nodeResultTrace initial.rip
  | .endpointResult => endpointResultTrace initial.rip
  | .refresh j => deadlineTrace initial.rip l.scratch.base (record l j.val).base
  | .leave => finishTrace initial

inductive Step (c : Driver l i a code initial) :
    RequestsResend.Op → Cpu → Event → Cpu → Prop where
  | body {s t part xs}
      (path : Replay initial.rip (continuation initial) s xs t)
      (len : xs.length = (localTrace initial l part).length) :
      Step c (.body part) s (.body xs) t
  | node {s u t j xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (nodeEvents initial.rip (l.sp+8#64)).length)
      (child : Requirements.ByteEqual.X86_64.Completed u t ys) :
      Step c (.node j) s (.node xs ys) t
  | endpoint {s u t j xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (endpointEvents initial.rip (l.sp+8#64)).length)
      (child : Requirements.ByteEqual.X86_64.Completed u t ys) :
      Step c (.endpoint j) s (.endpoint xs ys) t
  | message {s u t j xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (messageEvents initial.rip (l.sp+8#64)).length)
      (child : RequestMessage.X86_64.completed u t ys) :
      Step c (.message j) s (.message xs ys) t
  | send {s u t j xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (sendEvents initial.rip (l.sp+8#64)).length)
      (child : SendMessage.X86_64.Execution (c j) u ys t) :
      Step c (.send j) s (.send xs ys) t
  | nonce {s u t j xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (nonceEvents initial.rip (l.sp+8#64)).length)
      (child : Copy.X86_64.Completed u t ys) :
      Step c (.nonce j) s (.nonce xs ys) t

def Execution (c : Driver l i a code initial) :=
  Chain (Step c) (script l (byteView initial.mem) a) initial

def Reached (c : Driver l i a code initial) :=
  RequestDispatch.Prefix (Step c) (script l (byteView initial.mem) a) initial


end Discv5.RequestsResend.X86_64
