import ImportedProofs.Discv5HandleMessage.ARM64Ledger

noncomputable section
namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open Discv5.Bucket.ARM64 (stack)
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)
variable {code : Word → Prop} {t : State}

open EthLib.Serialization.Rlp (Item)
open RequestDispatch (Chain)
variable {b : Directory} {h : Handler} {id : ByteArray} {xs : List Item} {u : State}
open Rlp.Reference (Record itemAt)
variable {c : Driver l code d b initial} {outcome : Decision} {fields : List Item} {rs : Array Record}

variable {m : Arm64.Memory}

def handlerSteps : (h : Handler) → HandlerTrace h → Nat
  | .ping, e => OnPing.ARM64.Trace.steps e
  | .pong, es => (List.map OnPong.ARM64.Event.steps es).sum
  | .findNode, es => (List.map OnFindNode.ARM64.Event.steps es).sum
  | .nodes, es => (List.map OnNodes.ARM64.Event.steps es).sum
  | .talkReq, e => OnTalkReq.ARM64.Trace.steps e

def Event.steps : Event → Nat
  | .native xs => xs.length
  | .copy xs => xs.length
  | .field xs => xs.length
  | .decoder xs => xs.length
  | .handler h e => handlerSteps h e

def handlerBudget (l : Layout) (m : Arm64.Memory)
    (d : SendMessage.Input) (b : Directory) (id : ByteArray)
    (xs : List EthLib.Serialization.Rlp.Item) (code : Address → Prop) (s : State) :
    (h : Handler) → HandlerDriver l m d b id xs code s h → Nat → Prop
  | .ping, c, n => OnPing.ARM64.Budget (pingInput l m d id) c s n
  | .pong, c, n => OnPong.ARM64.Budget c n
  | .findNode, c, n => OnFindNode.ARM64.Budget c n
  | .nodes, c, n => OnNodes.ARM64.Budget c n
  | .talkReq, c, n =>
      ∃ t ys w ws, ReqidOut.ARM64.Completed (OnTalkReq.ARM64.first s) t ys ∧
        MsgFinish.ARM64.Completed (Reply.ARM64.first (OnTalkReq.ARM64.second s.pc t)) w ws ∧
      n ≤ 22 + 111 + (20 + 6500 + SendMessage.ARM64.instructionBound c (Reply.ARM64.sendCall (OnTalkReq.ARM64.second s.pc t).pc w))

theorem handler_cost (driver : HandlerDriver l m d b id xs code s h)
    (e : HandlerTrace h)
    (bound : (service l m d b id xs code s h driver).bound)
    (run : (service l m d b id xs code s h driver).run e t) :
    handlerBudget l m d b id xs code s h driver (handlerSteps h e) := by
  cases h
  · exact bound e t run
  · exact (bound e t run).2
  · exact (bound e t run).2
  · exact (bound e t run).2
  · obtain ⟨v,ys,w,ws,first,second,limit⟩ := bound
    exact ⟨v,ys,w,ws,first,second,limit e t run⟩

end Discv5.HandleMessage.ARM64
