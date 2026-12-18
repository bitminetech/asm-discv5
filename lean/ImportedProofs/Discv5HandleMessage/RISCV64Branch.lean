import ImportedProofs.Discv5HandleMessage.RISCV64PingRunService
import ImportedProofs.Discv5HandleMessage.RISCV64PongRunService
import ImportedProofs.Discv5HandleMessage.RISCV64FindNodeRunService
import ImportedProofs.Discv5HandleMessage.RISCV64NodesRunService
import ImportedProofs.Discv5HandleMessage.RISCV64TalkReqRunService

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
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


open MsgFinish (nativeBytes)
variable {m : Arm64.Memory} {d : SendMessage.Input} {b : Directory} {id : ByteArray}
  {xs : List EthLib.Serialization.Rlp.Item} {code : Address → Prop} {h : Handler}
  {sp : Address} {r : OnAddNode.Reader}

def HandlerDriver (p : Placement) (base : Address) (l : Layout) (m : Arm64.Memory)
    (d : SendMessage.Input) (b : Directory) (id : ByteArray)
    (xs : List EthLib.Serialization.Rlp.Item) (code : Address → Prop) (s : Machine) : Handler → Type
  | .ping => SendMessage.RISCV64.Context p l d (Reply.loan l (OnPing.loan l code))
  | .pong => OnPong.RISCV64.Driver p base l (pongInput l m b id xs) d code s
  | .findNode => OnFindNode.RISCV64.Driver p base l (findInput d b id xs) d code s
  | .nodes => OnNodes.RISCV64.Driver p base l (nodesInput l m d b id xs) d code s
  | .talkReq => SendMessage.RISCV64.Context p l d (Reply.loan l (OnTalkReq.loan l code))

def HandlerTrace : Handler → Type
  | .ping => OnPing.RISCV64.Trace
  | .pong => List OnPong.RISCV64.Event
  | .findNode => List OnFindNode.RISCV64.Event
  | .nodes => List OnNodes.RISCV64.Event
  | .talkReq => OnTalkReq.RISCV64.Trace

def frame (l : Layout) : Handler → Crypto.Baseline.Region
  | .ping => OnPing.outer l
  | .pong => OnPong.own l
  | .findNode => OnFindNode.own l
  | .nodes => OnPong.own l
  | .talkReq => OnTalkReq.outer l

def service (p : Placement) (base : Address) (l : Layout) (m : Arm64.Memory)
    (d : SendMessage.Input) (b : Directory) (id : ByteArray)
    (xs : List EthLib.Serialization.Rlp.Item) (code : Address → Prop) (s : Machine) :
    (h : Handler) → HandlerDriver p base l m d b id xs code s h → Service (HandlerTrace h)
  | .ping, c => OnPing.RISCV64.dispatchService p base l d (pingInput l m d id) (⟨24,.bytes id :: xs⟩ : OnPing.Table) code s c
  | .pong, c => OnPong.RISCV64.dispatchService p base l (pongInput l m b id xs) d code s c
  | .findNode, c => OnFindNode.RISCV64.dispatchService p base l (findInput d b id xs) d code s c
  | .nodes, c => OnNodes.RISCV64.dispatchService p base l (nodesInput l m d b id xs) d code s c
  | .talkReq, c => OnTalkReq.RISCV64.dispatchService p base l d (nativeBytes id) code s c

theorem service_certified (c : HandlerDriver p base l m d b id xs code s h) :
    Certified p code s (service p base l m d b id xs code s h c) := by
  cases h
  · exact OnPing.RISCV64.dispatch_certified p base l d (pingInput l m d id) (⟨24,.bytes id :: xs⟩ : OnPing.Table) code s c
  · exact OnPong.RISCV64.dispatch_certified p base l (pongInput l m b id xs) d code s c
  · exact OnFindNode.RISCV64.dispatch_certified p base l (findInput d b id xs) d code s c
  · exact OnNodes.RISCV64.dispatch_certified p base l (nodesInput l m d b id xs) d code s c
  · exact OnTalkReq.RISCV64.dispatch_certified p base l d (nativeBytes id) code s c

/-- Child loader grants, stack, response layout and the original active
    lookup row. Neither decoding nor entry registers are supplied here. -/
def Mapping (p : Placement) (base : Address) (l : Layout) (m : Arm64.Memory)
    (d : SendMessage.Input) (b : Directory) (id : ByteArray)
    (xs : List EthLib.Serialization.Rlp.Item) (code : Address → Prop) (s : Machine)
    (r : OnAddNode.Reader) :
    (h : Handler) → HandlerDriver p base l m d b id xs code s h → Prop
  | .ping, c =>
      OnPing.RISCV64.SaveMap p s base ∧ ∃ room : ReplyRoom l d (OnPing.response (pingInput l m d id)) code,
        OnPing.RISCV64.MessageHost room.area.valid base (pingInput l m d id) (⟨24,.bytes id :: xs⟩ : OnPing.Table) c s
  | .pong, c =>
      OnPong.RISCV64.SaveMap p s base ∧ OnPong.RISCV64.MessageHost c
  | .findNode, c =>
      OnFindNode.RISCV64.SaveMap p s base ∧ OnFindNode.RISCV64.MessageHost c
  | .nodes, c =>
      OnNodes.RISCV64.SaveMap p s base ∧ (OnNodes.Selected (nodesInput l m d b id xs) → OnNodes.UsableLookup
        (OnNodes.activeRow r l (nodesInput l m d b id xs))) ∧
        OnNodes.RISCV64.MessageHost c
  | .talkReq, c =>
      OnTalkReq.RISCV64.SaveMap p s base ∧ ∃ room : ReplyRoom l d (OnTalkReq.response (nativeBytes id)) code,
        OnTalkReq.RISCV64.MessageHost room.area.valid base (nativeBytes id) c s

theorem handler_entry {c : HandlerDriver p base l m d b id xs code s h}
    (arch : l.isa = .riscv64) (allocation : FrameAt (frame l h) sp)
    (grants : Mapping p base l m d b id xs code s r h c)
    (pc : s.regs.get? .PC = some base) (reg : s.regs.get? .x2 = some sp)
    (saved : ∀ j < 13, ∃ v, savedGpr s j = some v)
    (work : s.regs.get? .x10 = some l.scratch.base)
    (data : Supplied l m (ramView p s) d b id xs h)
    (stored : Stored l (ramView p s) body id xs)
    (views : OnNodes.Views r m)
    (needs : Needs l m d b id xs h)
    (held : Retained l m (ramView p s)) :
    (service p base l m d b id xs code s h c).entry := by
  cases h
  · obtain ⟨mapping,room,host⟩ := grants
    exact OnPing.RISCV64.from_dispatch arch allocation mapping pc reg saved work
      data stored room host
  · obtain ⟨mapping,host⟩ := grants
    exact OnPong.RISCV64.from_dispatch arch allocation mapping pc reg saved work
      data host
  · obtain ⟨mapping,host⟩ := grants
    exact OnFindNode.RISCV64.from_dispatch arch allocation mapping pc reg saved work
      data host
  · obtain ⟨mapping,usable,host⟩ := grants
    exact OnNodes.RISCV64.from_dispatch arch allocation mapping pc reg saved work
      data views needs held usable host
  · obtain ⟨mapping,room,host⟩ := grants
    exact OnTalkReq.RISCV64.from_dispatch arch allocation mapping pc reg saved work
      data stored room host

end Discv5.HandleMessage.RISCV64
