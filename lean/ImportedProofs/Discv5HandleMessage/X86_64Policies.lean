import ImportedProofs.Discv5HandleMessage.X86_64PingPolicy
import ImportedProofs.Discv5HandleMessage.X86_64PongPolicy
import ImportedProofs.Discv5HandleMessage.X86_64FindNodePolicy
import ImportedProofs.Discv5HandleMessage.X86_64NodesPolicy
import ImportedProofs.Discv5HandleMessage.X86_64TalkReqPolicy

import ImportedProofs.Discv5HandleMessage.X86_64Branch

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

variable {t : Cpu} {m' : Arm64.Memory} {d' : SendMessage.Input} {b' : Directory}

def handlerPolicy (auth : MsgFinish.X86_64.Authority) (l : Layout) (m m' : Arm64.Memory)
    (d d' : SendMessage.Input) (b b' : Directory) (id : ByteArray)
    (xs : List EthLib.Serialization.Rlp.Item) (code : Address → Prop) (s t : Cpu) :
    (h : Handler) → HandlerDriver l m d b id xs code s h →
      HandlerDriver l m' d' b' id xs code t h → Policy (HandlerTrace h)
  | .ping, c, c' =>
    OnPing.X86_64.dispatchPolicy auth l d d' (pingInput l m d id) (pingInput l m' d' id) (⟨24,.bytes id :: xs⟩ : OnPing.Table) code s t c c'
  | .pong, c, c' =>
    OnPong.X86_64.dispatchPolicy auth l (pongInput l m b id xs) (pongInput l m' b' id xs) d d' code s t c c'
  | .findNode, c, c' =>
    OnFindNode.X86_64.dispatchPolicy auth l (findInput d b id xs) (findInput d' b' id xs) d d' code s t c c'
  | .nodes, c, c' =>
    OnNodes.X86_64.dispatchPolicy auth l (nodesInput l m d b id xs) (nodesInput l m' d' b' id xs) d d' code s t c c'
  | .talkReq, c, c' =>
    OnTalkReq.X86_64.dispatchPolicy auth l d d' (nativeBytes id) code s t c c'

theorem checked_policy (c : HandlerDriver l m d b id xs code s h) (c' : HandlerDriver l m' d' b' id xs code t h) :
    (handlerPolicy auth l m m' d d' b b' id xs code s t h c c').Checked
      (service auth l m d b id xs code s h c)
      (service auth l m' d' b' id xs code t h c') := by
  cases h
  · exact OnPing.X86_64.policy_checked auth l d d' (pingInput l m d id) (pingInput l m' d' id) (⟨24,.bytes id :: xs⟩ : OnPing.Table) code s t c c'
  · exact OnPong.X86_64.policy_checked auth l (pongInput l m b id xs) (pongInput l m' b' id xs) d d' code s t c c'
  · exact OnFindNode.X86_64.policy_checked auth l (findInput d b id xs) (findInput d' b' id xs) d d' code s t c c'
  · exact OnNodes.X86_64.policy_checked auth l (nodesInput l m d b id xs) (nodesInput l m' d' b' id xs) d d' code s t c c'
  · exact OnTalkReq.X86_64.policy_checked auth l d d' (nativeBytes id) code s t c c'

end Discv5.HandleMessage.X86_64
