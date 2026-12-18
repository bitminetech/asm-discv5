import ImportedProofs.Discv5HandleMessage.ARM64PingPolicy
import ImportedProofs.Discv5HandleMessage.ARM64PongPolicy
import ImportedProofs.Discv5HandleMessage.ARM64FindNodePolicy
import ImportedProofs.Discv5HandleMessage.ARM64NodesPolicy
import ImportedProofs.Discv5HandleMessage.ARM64TalkReqPolicy

import ImportedProofs.Discv5HandleMessage.ARM64Branch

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

variable {t : State} {m' : Arm64.Memory} {d' : SendMessage.Input} {b' : Directory}

def handlerPolicy (l : Layout) (m m' : Arm64.Memory)
    (d d' : SendMessage.Input) (b b' : Directory) (id : ByteArray)
    (xs : List EthLib.Serialization.Rlp.Item) (code : Address → Prop) (s t : State) :
    (h : Handler) → HandlerDriver l m d b id xs code s h →
      HandlerDriver l m' d' b' id xs code t h → Policy (HandlerTrace h)
  | .ping, c, c' =>
    OnPing.ARM64.dispatchPolicy l d d' (pingInput l m d id) (pingInput l m' d' id) (⟨24,.bytes id :: xs⟩ : OnPing.Table) code s t c c'
  | .pong, c, c' =>
    OnPong.ARM64.dispatchPolicy l (pongInput l m b id xs) (pongInput l m' b' id xs) d d' code s t c c'
  | .findNode, c, c' =>
    OnFindNode.ARM64.dispatchPolicy l (findInput d b id xs) (findInput d' b' id xs) d d' code s t c c'
  | .nodes, c, c' =>
    OnNodes.ARM64.dispatchPolicy l (nodesInput l m d b id xs) (nodesInput l m' d' b' id xs) d d' code s t c c'
  | .talkReq, c, c' =>
    OnTalkReq.ARM64.dispatchPolicy l d d' (nativeBytes id) code s t c c'

theorem checked_policy (c : HandlerDriver l m d b id xs code s h) (c' : HandlerDriver l m' d' b' id xs code t h) :
    (handlerPolicy l m m' d d' b b' id xs code s t h c c').Checked
      (service l m d b id xs code s h c)
      (service l m' d' b' id xs code t h c') := by
  cases h
  · exact OnPing.ARM64.policy_checked l d d' (pingInput l m d id) (pingInput l m' d' id) (⟨24,.bytes id :: xs⟩ : OnPing.Table) code s t c c'
  · exact OnPong.ARM64.policy_checked l (pongInput l m b id xs) (pongInput l m' b' id xs) d d' code s t c c'
  · exact OnFindNode.ARM64.policy_checked l (findInput d b id xs) (findInput d' b' id xs) d d' code s t c c'
  · exact OnNodes.ARM64.policy_checked l (nodesInput l m d b id xs) (nodesInput l m' d' b' id xs) d d' code s t c c'
  · exact OnTalkReq.ARM64.policy_checked l d d' (nativeBytes id) code s t c c'

end Discv5.HandleMessage.ARM64
