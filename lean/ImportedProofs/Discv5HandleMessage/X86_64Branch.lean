import ImportedProofs.Discv5HandleMessage.X86_64PingRunService
import ImportedProofs.Discv5HandleMessage.X86_64PongRunService
import ImportedProofs.Discv5HandleMessage.X86_64FindNodeRunService
import ImportedProofs.Discv5HandleMessage.X86_64NodesRunService
import ImportedProofs.Discv5HandleMessage.X86_64TalkReqRunService

noncomputable section

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}


open MsgFinish (nativeBytes)
variable {auth : MsgFinish.X86_64.Authority}
variable {m : Arm64.Memory} {d : SendMessage.Input} {b : Directory} {id : ByteArray}
  {xs : List EthLib.Serialization.Rlp.Item} {code : Address → Prop} {h : Handler}
  {sp : Address} {r : OnAddNode.Reader}

def HandlerDriver (l : Layout) (m : Arm64.Memory)
    (d : SendMessage.Input) (b : Directory) (id : ByteArray)
    (xs : List EthLib.Serialization.Rlp.Item) (code : Address → Prop) (s : Cpu) : Handler → Type
  | .ping => SendMessage.X86_64.Context l d (Reply.loan l (OnPing.loan l code))
  | .pong => OnPong.X86_64.Driver l (pongInput l m b id xs) d code s
  | .findNode => OnFindNode.X86_64.Driver l (findInput d b id xs) d code s
  | .nodes => OnNodes.X86_64.Driver l (nodesInput l m d b id xs) d code s
  | .talkReq => SendMessage.X86_64.Context l d (Reply.loan l (OnTalkReq.loan l code))

def HandlerTrace : Handler → Type
  | .ping => OnPing.X86_64.Trace
  | .pong => List OnPong.X86_64.Event
  | .findNode => List OnFindNode.X86_64.Event
  | .nodes => List OnNodes.X86_64.Event
  | .talkReq => OnTalkReq.X86_64.Trace

def frame (l : Layout) : Handler → Crypto.Baseline.Region
  | .ping => OnPing.outer l
  | .pong => OnPong.own l
  | .findNode => OnFindNode.own l
  | .nodes => OnPong.own l
  | .talkReq => OnTalkReq.outer l

def service (auth : MsgFinish.X86_64.Authority) (l : Layout) (m : Arm64.Memory)
    (d : SendMessage.Input) (b : Directory) (id : ByteArray)
    (xs : List EthLib.Serialization.Rlp.Item) (code : Address → Prop) (s : Cpu) :
    (h : Handler) → HandlerDriver l m d b id xs code s h → Service (HandlerTrace h)
  | .ping, c => OnPing.X86_64.dispatchService auth l d (pingInput l m d id) (⟨24,.bytes id :: xs⟩ : OnPing.Table) code s c
  | .pong, c => OnPong.X86_64.dispatchService auth l (pongInput l m b id xs) d code s c
  | .findNode, c => OnFindNode.X86_64.dispatchService auth l (findInput d b id xs) d code s c
  | .nodes, c => OnNodes.X86_64.dispatchService auth l (nodesInput l m d b id xs) d code s c
  | .talkReq, c => OnTalkReq.X86_64.dispatchService auth l d (nativeBytes id) code s c

theorem service_certified (c : HandlerDriver l m d b id xs code s h) :
    Certified code s (service auth l m d b id xs code s h c) := by
  cases h
  · exact OnPing.X86_64.dispatch_certified auth l d (pingInput l m d id) (⟨24,.bytes id :: xs⟩ : OnPing.Table) code s c
  · exact OnPong.X86_64.dispatch_certified auth l (pongInput l m b id xs) d code s c
  · exact OnFindNode.X86_64.dispatch_certified auth l (findInput d b id xs) d code s c
  · exact OnNodes.X86_64.dispatch_certified auth l (nodesInput l m d b id xs) d code s c
  · exact OnTalkReq.X86_64.dispatch_certified auth l d (nativeBytes id) code s c

/-- Child loader grants, stack, response layout and the original active
    lookup row. Neither decoding nor entry registers are supplied here. -/
def Mapping (auth : MsgFinish.X86_64.Authority) (l : Layout) (m : Arm64.Memory)
    (d : SendMessage.Input) (b : Directory) (id : ByteArray)
    (xs : List EthLib.Serialization.Rlp.Item) (code : Address → Prop) (s : Cpu)
    (r : OnAddNode.Reader) :
    (h : Handler) → HandlerDriver l m d b id xs code s h → Prop
  | .ping, c =>
      OnPing.X86_64.SaveMap s ∧ ∃ room : ReplyRoom l d (OnPing.response (pingInput l m d id)) code,
        OnPing.X86_64.MessageHost room.area.valid auth (pingInput l m d id) (⟨24,.bytes id :: xs⟩ : OnPing.Table) c s
  | .pong, c =>
      OnPong.X86_64.SaveMap s ∧ OnPong.X86_64.MessageHost auth c
  | .findNode, c =>
      OnFindNode.X86_64.SaveMap s ∧ OnFindNode.X86_64.MessageHost auth c
  | .nodes, c =>
      OnNodes.X86_64.SaveMap s ∧ (OnNodes.Selected (nodesInput l m d b id xs) → OnNodes.UsableLookup
        (OnNodes.activeRow r l (nodesInput l m d b id xs))) ∧
        OnNodes.X86_64.MessageHost auth c
  | .talkReq, c =>
      OnTalkReq.X86_64.SaveMap s ∧ ∃ room : ReplyRoom l d (OnTalkReq.response (nativeBytes id)) code,
        OnTalkReq.X86_64.MessageHost room.area.valid auth (nativeBytes id) c s

theorem handler_entry {c : HandlerDriver l m d b id xs code s h}
    (arch : l.isa = .x86_64) (allocation : FrameAt (frame l h) sp)
    (grants : Mapping auth l m d b id xs code s r h c)
    (live : s.ms = none)
    (atSP : s.regs.rsp = sp - 8#64) (direction : s.flags.df = false)
    (work : s.regs.rdi = l.scratch.base)
    (data : Supplied l m (byteView s.mem) d b id xs h)
    (stored : Stored l (byteView s.mem) body id xs)
    (views : OnNodes.Views r m)
    (needs : Needs l m d b id xs h)
    (held : Retained l m (byteView s.mem)) :
    (service auth l m d b id xs code s h c).entry := by
  cases h
  · obtain ⟨mapping,room,host⟩ := grants
    exact OnPing.X86_64.from_dispatch arch allocation mapping live atSP direction work
      data stored room host
  · obtain ⟨mapping,host⟩ := grants
    exact OnPong.X86_64.from_dispatch arch allocation mapping live atSP direction work
      data host
  · obtain ⟨mapping,host⟩ := grants
    exact OnFindNode.X86_64.from_dispatch arch allocation mapping live atSP direction work
      data host
  · obtain ⟨mapping,usable,host⟩ := grants
    exact OnNodes.X86_64.from_dispatch arch allocation mapping live atSP direction work
      data views needs held usable host
  · obtain ⟨mapping,room,host⟩ := grants
    exact OnTalkReq.X86_64.from_dispatch arch allocation mapping live atSP direction work
      data stored room host

end Discv5.HandleMessage.X86_64
