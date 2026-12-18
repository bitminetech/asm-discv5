import ImportedProofs.Discv5HandleMessage.RISCV64Ledger

noncomputable section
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

variable {m : Arm64.Memory}

def handlerSteps : (h : Handler) → HandlerTrace h → Nat
  | .ping, e => OnPing.RISCV64.Trace.steps e
  | .pong, es => (List.map OnPong.RISCV64.Event.steps es).sum
  | .findNode, es => (List.map OnFindNode.RISCV64.Event.steps es).sum
  | .nodes, es => (List.map OnNodes.RISCV64.Event.steps es).sum
  | .talkReq, e => OnTalkReq.RISCV64.Trace.steps e

def Event.steps : Event → Nat
  | .native xs => xs.length
  | .copy xs => xs.length
  | .field xs => xs.length
  | .decoder xs => xs.length
  | .handler h e => handlerSteps h e

def handlerBudget (p : Placement) (base : Address) (l : Layout) (m : Arm64.Memory)
    (d : SendMessage.Input) (b : Directory) (id : ByteArray)
    (xs : List EthLib.Serialization.Rlp.Item) (code : Address → Prop) (s : Machine) :
    (h : Handler) → HandlerDriver p base l m d b id xs code s h → Nat → Prop
  | .ping, c, n => OnPing.RISCV64.Budget base (pingInput l m d id) c s n
  | .pong, c, n => OnPong.RISCV64.Budget c n
  | .findNode, c, n => OnFindNode.RISCV64.Budget c n
  | .nodes, c, n => OnNodes.RISCV64.Budget c n
  | .talkReq, c, n =>
      ∃ t ys w ws, ReqidOut.RISCV64.Completed (OnTalkReq.RISCV64.childPC base .identifier) (OnTalkReq.RISCV64.first p base s l) t ys ∧
        MsgFinish.RISCV64.Completed (Reply.RISCV64.childPC (OnTalkReq.RISCV64.childPC base .reply) .finishMessage) (Reply.RISCV64.first p (OnTalkReq.RISCV64.childPC base .reply) (OnTalkReq.RISCV64.second p base l (MsgFinish.nativeBytes id) t) l) w ws ∧
      n ≤ 37 + 171 + (35 + 9200 + SendMessage.RISCV64.instructionBound c (Reply.RISCV64.sendCall w (OnTalkReq.RISCV64.childPC base .reply) l.scratch.base))

theorem handler_cost (driver : HandlerDriver p base l m d b id xs code s h)
    (e : HandlerTrace h)
    (bound : (service p base l m d b id xs code s h driver).bound)
    (run : (service p base l m d b id xs code s h driver).run e t) :
    handlerBudget p base l m d b id xs code s h driver (handlerSteps h e) := by
  cases h
  · exact bound e t run
  · exact (bound e t run).2
  · exact (bound e t run).2
  · exact (bound e t run).2
  · obtain ⟨v,ys,w,ws,first,second,limit⟩ := bound
    exact ⟨v,ys,w,ws,first,second,limit e t run⟩

end Discv5.HandleMessage.RISCV64
