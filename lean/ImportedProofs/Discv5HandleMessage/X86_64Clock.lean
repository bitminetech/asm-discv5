import ImportedProofs.Discv5HandleMessage.X86_64Contract

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}



open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.X86_64 (fixedRegs)
variable {auth : MsgFinish.X86_64.Authority}
variable {code : Word → Prop} {t : Cpu}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : Cpu}
open Rlp.Reference (Record itemAt)
variable {c : Driver auth l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}


variable {other s' t' : Cpu} {d' : SendMessage.Input} {b' : Directory}
  {c' : Driver auth l code d' b' other}

structure Costs where
  native : List Access → Nat
  copy : List Copy.X86_64.Observation → Nat
  decoder : List Rlp.Baseline.Event → Nat
  field : List Discv5.Model.MsgField.X86_64.Observation → Nat
  ping : OnPing.X86_64.Trace → Nat
  pong : List OnPong.X86_64.Event → Nat
  findNode : List OnFindNode.X86_64.Event → Nat
  nodes : OnNodes.X86_64.Costs
  talkReq : OnTalkReq.X86_64.Trace → Nat

def childTime (cost : Costs) (l : Layout) (m : Arm64.Memory)
    (d : SendMessage.Input) (b : Directory) (id : ByteArray) (xs : List Item) :
    (h : Handler) → HandlerTrace h → HandlerTrace h → Nat → Nat → Prop
  | .ping, e, f, n, k => n = cost.ping e ∧ k = cost.ping f
  | .pong, e, f, n, k => n = cost.pong e ∧ k = cost.pong f
  | .findNode, e, f, n, k => n = cost.findNode e ∧ k = cost.findNode f
  | .nodes, e, f, n, k =>
      OnNodes.X86_64.Charges cost.nodes l (nodesInput l m d b id xs) e f n k
  | .talkReq, e, f, n, k => n = cost.talkReq e ∧ k = cost.talkReq f

theorem child_time {sp sp' : Word}
    {v : HandlerDriver (childLayout l sp) (byteView initial.mem) d b id xs code s h}
    {w : HandlerDriver (childLayout l sp') (byteView other.mem) d' b' id xs code s' h}
    {policy : Policy (HandlerTrace h)} (selected : MatchPolicy (auth := auth) v w policy)
    (cost : Costs) {e f} (timed : policy.timed e f) :
    ∃ n, childTime cost (childLayout l sp) (byteView initial.mem) d b id xs h e f n n := by
  obtain ⟨eq,chosen⟩ := selected
  subst sp'
  subst policy
  cases h
  · exact ⟨_,rfl,timed cost.ping⟩
  · exact ⟨_,rfl,timed cost.pong⟩
  · exact ⟨_,rfl,timed cost.findNode⟩
  · exact timed cost.nodes
  · exact ⟨_,rfl,timed cost.talkReq⟩

inductive Charge (cost : Costs) (c : Driver auth l code d b initial) :
    Part Access → Event × Event → Nat → Nat → Prop where
  | native {ops} : Charge cost c (.native ops) (.native ops,.native ops)
      (cost.native ops) (cost.native ops)
  | copy {payload dst src n ys} : Charge cost c (.copy payload dst src n) (.copy ys,.copy ys)
      (cost.copy ys) (cost.copy ys)
  | field {fields ys} : Charge cost c (.field fields) (.field ys,.field ys)
      (cost.field ys) (cost.field ys)
  | decoder {body ys} : Charge cost c (.decode body) (.decoder ys,.decoder ys)
      (cost.decoder ys) (cost.decoder ys)
  | handler {id xs h ys zs n k}
      (time : childTime cost (childLayout l (c.child h)) (byteView initial.mem) d b id xs h ys zs n k) :
      Charge cost c (.handle id xs h) (.handler h ys,.handler h zs) n k

inductive Charges (cost : Costs) (c : Driver auth l code d b initial) :
    List (Part Access) → List (Event × Event) → Nat → Nat → Prop where
  | nil : Charges cost c [] [] 0 0
  | cons {op ops e es n k m j} (first : Charge cost c op e n k)
      (rest : Charges cost c ops es m j) : Charges cost c (op::ops) (e::es) (n+m) (k+j)

theorem equal_time (cost : Costs) {ops a b trace}
    (both : Chain (Coupled c c') ops a trace b) :
    ∃ n, Charges cost c ops trace n n := by
  induction both with
  | nil => exact ⟨0,.nil⟩
  | cons one _ ih =>
    obtain ⟨_,rest⟩ := ih
    cases one.2.2 with
    | native => exact ⟨_,.cons .native rest⟩
    | copy => exact ⟨_,.cons .copy rest⟩
    | field => exact ⟨_,.cons .field rest⟩
    | decoder => exact ⟨_,.cons .decoder rest⟩
    | handler _ chosen _ _ _ timed =>
      obtain ⟨_,time⟩ := child_time chosen cost timed
      exact ⟨_,.cons (.handler time) rest⟩

end Discv5.HandleMessage.X86_64
