import ImportedProofs.Discv5HandleMessage.RISCV64Contract

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


variable {initial : Machine}
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.RISCV64 (fixedRegs)
open Discv5.Bucket.RISCV64 (pushState)
variable {code : Word → Prop} {t : Machine}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.SailPort hiding Machine
open Discv5.Reseed.RISCV64
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : Machine}
open Rlp.Reference (Record itemAt)
variable {c : Driver p base l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}


variable {other s' t' : Machine} {d' : SendMessage.Input} {b' : Directory}
  {c' : Driver p base l code d' b' other}

structure Costs where
  native : List Access → Nat
  copy : List Copy.RISCV64.Access → Nat
  decoder : List Rlp.Baseline.Event → Nat
  field : List Discv5.Model.MsgField.RISCV64.Observation → Nat
  ping : OnPing.RISCV64.Trace → Nat
  pong : List OnPong.RISCV64.Event → Nat
  findNode : List OnFindNode.RISCV64.Event → Nat
  nodes : OnNodes.RISCV64.Costs
  talkReq : OnTalkReq.RISCV64.Trace → Nat

def childTime (cost : Costs) (p : Placement) (base : Address) (l : Layout) (m : Arm64.Memory)
    (d : SendMessage.Input) (b : Directory) (id : ByteArray) (xs : List Item) :
    (h : Handler) → HandlerTrace h → HandlerTrace h → Nat → Nat → Prop
  | .ping, e, f, n, k => n = cost.ping e ∧ k = cost.ping f
  | .pong, e, f, n, k => n = cost.pong e ∧ k = cost.pong f
  | .findNode, e, f, n, k => n = cost.findNode e ∧ k = cost.findNode f
  | .nodes, e, f, n, k =>
      OnNodes.RISCV64.Charges cost.nodes l (nodesInput l m d b id xs) p (childPC base (callee .nodes)) e f n k
  | .talkReq, e, f, n, k => n = cost.talkReq e ∧ k = cost.talkReq f

theorem child_time {sp sp' : Word}
    {v : HandlerDriver p (childPC base (callee h)) (childLayout l sp) (ramView p initial) d b id xs code s h}
    {w : HandlerDriver p (childPC base (callee h)) (childLayout l sp') (ramView p other) d' b' id xs code s' h}
    {policy : Policy (HandlerTrace h)} (selected : MatchPolicy (base := base) v w policy)
    (cost : Costs) {e f} (timed : policy.timed e f) :
    ∃ n, childTime cost p base (childLayout l sp) (ramView p initial) d b id xs h e f n n := by
  obtain ⟨eq,chosen⟩ := selected
  subst sp'
  subst policy
  cases h
  · exact ⟨_,rfl,timed cost.ping⟩
  · exact ⟨_,rfl,timed cost.pong⟩
  · exact ⟨_,rfl,timed cost.findNode⟩
  · exact timed cost.nodes
  · exact ⟨_,rfl,timed cost.talkReq⟩

inductive Charge (cost : Costs) (c : Driver p base l code d b initial) :
    Part Access → Event × Event → Nat → Nat → Prop where
  | native {ops} : Charge cost c (.native ops) (.native ops,.native ops)
      (cost.native ops) (cost.native ops)
  | copy {payload dst src n ys} : Charge cost c (.copy payload dst src n) (.copy ys,.copy ys)
      (cost.copy ys) (cost.copy ys)
  | field {fields ys} : Charge cost c (.field fields) (.field ys,.field ys)
      (cost.field ys) (cost.field ys)
  | decoder {body ys zs} : Charge cost c (.decode body) (.decoder ys,.decoder zs)
      (cost.decoder (parseTrace c.pl l body)) (cost.decoder (parseTrace c.pl l body))
  | handler {id xs h ys zs n k}
      (time : childTime cost p base (childLayout l (c.child h)) (ramView p initial) d b id xs h ys zs n k) :
      Charge cost c (.handle id xs h) (.handler h ys,.handler h zs) n k

inductive Charges (cost : Costs) (c : Driver p base l code d b initial) :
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

end Discv5.HandleMessage.RISCV64
