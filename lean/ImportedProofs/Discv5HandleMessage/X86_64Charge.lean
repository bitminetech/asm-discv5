import ImportedProofs.Discv5HandleMessage.X86_64Ledger

noncomputable section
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

variable {m : Arm64.Memory}

def handlerSteps : (h : Handler) → HandlerTrace h → Nat
  | .ping, e => OnPing.X86_64.Trace.steps e
  | .pong, es => (List.map OnPong.X86_64.Event.steps es).sum
  | .findNode, es => (List.map OnFindNode.X86_64.Event.steps es).sum
  | .nodes, es => (List.map OnNodes.X86_64.Event.steps es).sum
  | .talkReq, e => OnTalkReq.X86_64.Trace.steps e

def Event.steps : Event → Nat
  | .native xs => xs.length
  | .copy xs => xs.length
  | .field xs => xs.length
  | .decoder xs => xs.length
  | .handler h e => handlerSteps h e

def handlerBudget (auth : MsgFinish.X86_64.Authority) (l : Layout) (m : Arm64.Memory)
    (d : SendMessage.Input) (b : Directory) (id : ByteArray)
    (xs : List EthLib.Serialization.Rlp.Item) (code : Address → Prop) (s : Cpu) :
    (h : Handler) → HandlerDriver l m d b id xs code s h → Nat → Prop
  | .ping, c, n => OnPing.X86_64.Budget (pingInput l m d id) c s n
  | .pong, c, n => OnPong.X86_64.Budget c n
  | .findNode, c, n => OnFindNode.X86_64.Budget auth c n
  | .nodes, c, n => OnNodes.X86_64.Budget c n
  | .talkReq, c, n =>
      ∃ t ys w ws, ReqidOut.X86_64.Completed (OnTalkReq.X86_64.first s) t ys ∧
        MsgFinish.X86_64.Completed (Reply.X86_64.first (OnTalkReq.X86_64.second s.rip t)) w ws ∧
      n ≤ 22 + 104 + (21 + 1400 + SendMessage.X86_64.instructionBound c (Reply.X86_64.sendCall (OnTalkReq.X86_64.second s.rip t).rip w))

theorem handler_cost (driver : HandlerDriver l m d b id xs code s h)
    (e : HandlerTrace h)
    (bound : (service auth l m d b id xs code s h driver).bound)
    (run : (service auth l m d b id xs code s h driver).run e t) :
    handlerBudget auth l m d b id xs code s h driver (handlerSteps h e) := by
  cases h
  · exact bound e t run
  · exact (bound e t run).2
  · exact (bound e t run).2
  · exact (bound e t run).2
  · obtain ⟨v,ys,w,ws,first,second,limit⟩ := bound
    exact ⟨v,ys,w,ws,first,second,limit e t run⟩

end Discv5.HandleMessage.X86_64
