import ImportedProofs.Discv5RequestStart.RISCV64Return
noncomputable section

namespace Discv5.RequestStart.RISCV64
open RequestDispatch
open Reply (upper)
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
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

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

abbrev Driver (p : Placement) (_base : Address) (l : Layout) (i : Input) (a : Args) (code : Address → Prop) (initial : Machine) :=
  ∀ j : Fin 32, SendMessage.RISCV64.Context p (selectSlot l j) (packet l a i (ramView p initial)) (Reply.loan l code)

inductive Event where
  | body (xs : List Access)
  | clear (xs : List Access) (ys : List Zero.RISCV64.Access)
  | node (xs : List Access) (ys : List Copy.RISCV64.Access)
  | message (xs : List Access) (ys : List RequestMessage.RISCV64.Access)
  | send (xs : List Access) (ys : List SendMessage.RISCV64.Event)
  | nonce (xs : List Access) (ys : List Copy.RISCV64.Access)

def localTrace (base : Address) (initial : Machine) (l : Layout) : Local → List Access
  | .enter => (startTrace base initial l)
  | .advance => advanceTrace base
  | .test j => markerTrace base (record l j).base
  | .fill j =>
      ((idTrace base l.scratch.base l.state (record l j.val).base ++ typedTrace base (record l j.val).base) ++
       deadlineTrace base l.scratch.base (record l j.val).base) ++ packedTrace base (record l j.val).base
  | .full => fullTrace base ++ exitTrace initial base
  | .found => [mark base 68] ++ exitTrace initial base

inductive Step (c : Driver p base l i a code initial) :
    RequestStart.Op → Machine → Event → Machine → Prop where
  | body {s t part xs}
      (path : BodyReplay base (link initial) s xs t)
      (len : xs.length = (localTrace base initial l part).length) :
      Step c (.body part) s (.body xs) t
  | clear {s u t j xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (clearEvents base).length)
      (child : Zero.RISCV64.Completed (childPC base .zero) u t ys) :
      Step c (.clear j) s (.clear xs ys) t
  | node {s u t j xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (nodeEvents base).length)
      (child : Copy.RISCV64.Call (childPC base .copy) u t ys) :
      Step c (.node j) s (.node xs ys) t
  | message {s u t j xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (messageEvents base).length)
      (child : RequestMessage.RISCV64.Completed (childPC base .message) u t ys) :
      Step c (.message j) s (.message xs ys) t
  | send {s u t j xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (sendEvents base).length)
      (child : SendMessage.RISCV64.Execution (c j) u ys t) :
      Step c (.send j) s (.send xs ys) t
  | nonce {s u t j xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (nonceEvents base).length)
      (child : Copy.RISCV64.Call (childPC base .copy) u t ys) :
      Step c (.nonce j) s (.nonce xs ys) t

def Execution (c : Driver p base l i a code initial) :=
  Chain (Step c) (script l (ramView p initial)) initial

def Reached (c : Driver p base l i a code initial) :=
  RequestDispatch.Prefix (Step c) (script l (ramView p initial)) initial


end Discv5.RequestStart.RISCV64
