import ImportedProofs.Discv5HandleMessage.ARM64PingRunService
import ImportedProofs.Discv5HandleMessage.ARM64PongRunService
import ImportedProofs.Discv5HandleMessage.ARM64FindNodeRunService
import ImportedProofs.Discv5HandleMessage.ARM64NodesRunService
import ImportedProofs.Discv5HandleMessage.ARM64TalkReqRunService

noncomputable section

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open MsgFinish (nativeBytes)
variable {m : Arm64.Memory} {d : SendMessage.Input} {b : Directory} {id : ByteArray}
  {xs : List EthLib.Serialization.Rlp.Item} {code : Address → Prop} {h : Handler}
  {sp : Address} {r : OnAddNode.Reader}

def HandlerDriver (l : Layout) (m : Arm64.Memory)
    (d : SendMessage.Input) (b : Directory) (id : ByteArray)
    (xs : List EthLib.Serialization.Rlp.Item) (code : Address → Prop) (s : State) : Handler → Type
  | .ping => SendMessage.ARM64.Context l d (Reply.loan l (OnPing.loan l code))
  | .pong => OnPong.ARM64.Driver l (pongInput l m b id xs) d code s
  | .findNode => OnFindNode.ARM64.Driver l (findInput d b id xs) d code s
  | .nodes => OnNodes.ARM64.Driver l (nodesInput l m d b id xs) d code s
  | .talkReq => SendMessage.ARM64.Context l d (Reply.loan l (OnTalkReq.loan l code))

def HandlerTrace : Handler → Type
  | .ping => OnPing.ARM64.Trace
  | .pong => List OnPong.ARM64.Event
  | .findNode => List OnFindNode.ARM64.Event
  | .nodes => List OnNodes.ARM64.Event
  | .talkReq => OnTalkReq.ARM64.Trace

def frame (l : Layout) : Handler → Crypto.Baseline.Region
  | .ping => OnPing.outer l
  | .pong => OnPong.own l
  | .findNode => OnFindNode.own l
  | .nodes => OnPong.own l
  | .talkReq => OnTalkReq.outer l

def service (l : Layout) (m : Arm64.Memory)
    (d : SendMessage.Input) (b : Directory) (id : ByteArray)
    (xs : List EthLib.Serialization.Rlp.Item) (code : Address → Prop) (s : State) :
    (h : Handler) → HandlerDriver l m d b id xs code s h → Service (HandlerTrace h)
  | .ping, c => OnPing.ARM64.dispatchService l d (pingInput l m d id) (⟨24,.bytes id :: xs⟩ : OnPing.Table) code s c
  | .pong, c => OnPong.ARM64.dispatchService l (pongInput l m b id xs) d code s c
  | .findNode, c => OnFindNode.ARM64.dispatchService l (findInput d b id xs) d code s c
  | .nodes, c => OnNodes.ARM64.dispatchService l (nodesInput l m d b id xs) d code s c
  | .talkReq, c => OnTalkReq.ARM64.dispatchService l d (nativeBytes id) code s c

theorem service_certified (c : HandlerDriver l m d b id xs code s h) :
    Certified code s (service l m d b id xs code s h c) := by
  cases h
  · exact OnPing.ARM64.dispatch_certified l d (pingInput l m d id) (⟨24,.bytes id :: xs⟩ : OnPing.Table) code s c
  · exact OnPong.ARM64.dispatch_certified l (pongInput l m b id xs) d code s c
  · exact OnFindNode.ARM64.dispatch_certified l (findInput d b id xs) d code s c
  · exact OnNodes.ARM64.dispatch_certified l (nodesInput l m d b id xs) d code s c
  · exact OnTalkReq.ARM64.dispatch_certified l d (nativeBytes id) code s c

/-- Child loader grants, stack, response layout and the original active
    lookup row. Neither decoding nor entry registers are supplied here. -/
def Mapping (l : Layout) (m : Arm64.Memory)
    (d : SendMessage.Input) (b : Directory) (id : ByteArray)
    (xs : List EthLib.Serialization.Rlp.Item) (code : Address → Prop) (s : State)
    (r : OnAddNode.Reader) :
    (h : Handler) → HandlerDriver l m d b id xs code s h → Prop
  | .ping, c =>
      OnPing.ARM64.SaveMap s ∧ ∃ room : ReplyRoom l d (OnPing.response (pingInput l m d id)) code,
        OnPing.ARM64.MessageHost room.area.valid (pingInput l m d id) (⟨24,.bytes id :: xs⟩ : OnPing.Table) c s
  | .pong, c =>
      OnPong.ARM64.SaveMap s ∧ OnPong.ARM64.MessageHost c
  | .findNode, c =>
      OnFindNode.ARM64.SaveMap s ∧ OnFindNode.ARM64.MessageHost c
  | .nodes, c =>
      OnNodes.ARM64.SaveMap s ∧ (OnNodes.Selected (nodesInput l m d b id xs) → OnNodes.UsableLookup
        (OnNodes.activeRow r l (nodesInput l m d b id xs))) ∧
        OnNodes.ARM64.MessageHost c
  | .talkReq, c =>
      OnTalkReq.ARM64.SaveMap s ∧ ∃ room : ReplyRoom l d (OnTalkReq.response (nativeBytes id)) code,
        OnTalkReq.ARM64.MessageHost room.area.valid (nativeBytes id) c s

theorem handler_entry {c : HandlerDriver l m d b id xs code s h}
    (arch : l.isa = .arm64) (allocation : FrameAt (frame l h) sp)
    (grants : Mapping l m d b id xs code s r h c)
    (live : s.status = .Running)
    (atSP : s.sp = sp)
    (work : s.readReg64 (.gpr 0) = l.scratch.base)
    (data : Supplied l m s.mem d b id xs h)
    (stored : Stored l s.mem body id xs)
    (views : OnNodes.Views r m)
    (needs : Needs l m d b id xs h)
    (held : Retained l m s.mem) :
    (service l m d b id xs code s h c).entry := by
  cases h
  · obtain ⟨mapping,room,host⟩ := grants
    exact OnPing.ARM64.from_dispatch arch allocation mapping live atSP work
      data stored room host
  · obtain ⟨mapping,host⟩ := grants
    exact OnPong.ARM64.from_dispatch arch allocation mapping live atSP work
      data host
  · obtain ⟨mapping,host⟩ := grants
    exact OnFindNode.ARM64.from_dispatch arch allocation mapping live atSP work
      data host
  · obtain ⟨mapping,usable,host⟩ := grants
    exact OnNodes.ARM64.from_dispatch arch allocation mapping live atSP work
      data views needs held usable host
  · obtain ⟨mapping,room,host⟩ := grants
    exact OnTalkReq.ARM64.from_dispatch arch allocation mapping live atSP work
      data stored room host

end Discv5.HandleMessage.ARM64
