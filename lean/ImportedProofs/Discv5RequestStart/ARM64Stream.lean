import ImportedProofs.Discv5RequestStart.ARM64Return
namespace Discv5.RequestStart.ARM64
open RequestDispatch
open Reply (upper)
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

abbrev Driver (l : Layout) (i : Input) (a : Args) (code : Address → Prop) (initial : State) :=
  ∀ j : Fin 32, SendMessage.ARM64.Context (selectSlot l j) (packet l a i initial.mem) (Reply.loan l code)

inductive Event where
  | body (xs : List Access)
  | clear (xs : List Access) (ys : List Zero.ARM64.Observation)
  | node (xs : List Access) (ys : List Copy.ARM64.Observation)
  | message (xs : List Access) (ys : List RequestMessage.ARM64.Access)
  | send (xs : List Access) (ys : List SendMessage.ARM64.Event)
  | nonce (xs : List Access) (ys : List Copy.ARM64.Observation)

def localTrace (initial : State) (l : Layout) : Local → List Access
  | .enter => (startTrace initial l)
  | .advance => advanceTrace initial.pc
  | .test j => markerTrace initial.pc (record l j).base
  | .fill j =>
      ((idTrace initial.pc l.scratch.base l.state (record l j.val).base ++ typedTrace initial.pc (record l j.val).base) ++
       deadlineTrace initial.pc l.scratch.base (record l j.val).base) ++ packedTrace initial.pc (record l j.val).base
  | .full => fullTrace initial.pc ++ finishTrace initial
  | .found => [mark initial.pc 63] ++ finishTrace initial

inductive Step (c : Driver l i a code initial) :
    RequestStart.Op → State → Event → State → Prop where
  | body {s t part xs}
      (path : Replay initial.pc (continuation initial) s xs t)
      (len : xs.length = (localTrace initial l part).length) :
      Step c (.body part) s (.body xs) t
  | clear {s u t j xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (clearEvents initial.pc).length)
      (child : Zero.ARM64.Completed u t ys) :
      Step c (.clear j) s (.clear xs ys) t
  | node {s u t j xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (nodeEvents initial.pc).length)
      (child : Copy.ARM64.Completed u t ys) :
      Step c (.node j) s (.node xs ys) t
  | message {s u t j xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (messageEvents initial.pc).length)
      (child : RequestMessage.ARM64.completed u t ys) :
      Step c (.message j) s (.message xs ys) t
  | send {s u t j xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (sendEvents initial.pc).length)
      (child : SendMessage.ARM64.Execution (c j) u ys t) :
      Step c (.send j) s (.send xs ys) t
  | nonce {s u t j xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (nonceEvents initial.pc).length)
      (child : Copy.ARM64.Completed u t ys) :
      Step c (.nonce j) s (.nonce xs ys) t

def Execution (c : Driver l i a code initial) :=
  Chain (Step c) (script l initial.mem) initial

def Reached (c : Driver l i a code initial) :=
  RequestDispatch.Prefix (Step c) (script l initial.mem) initial


end Discv5.RequestStart.ARM64
