import ImportedProofs.Discv5HandleMessage.RISCV64PingPolicy
import ImportedProofs.Discv5HandleMessage.RISCV64PongPolicy
import ImportedProofs.Discv5HandleMessage.RISCV64FindNodePolicy
import ImportedProofs.Discv5HandleMessage.RISCV64NodesPolicy
import ImportedProofs.Discv5HandleMessage.RISCV64TalkReqPolicy

import ImportedProofs.Discv5HandleMessage.RISCV64Branch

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

variable {t : Machine} {m' : Arm64.Memory} {d' : SendMessage.Input} {b' : Directory}

def handlerPolicy (p : Placement) (base : Address) (l : Layout) (m m' : Arm64.Memory)
    (d d' : SendMessage.Input) (b b' : Directory) (id : ByteArray)
    (xs : List EthLib.Serialization.Rlp.Item) (code : Address → Prop) (s t : Machine) :
    (h : Handler) → HandlerDriver p base l m d b id xs code s h →
      HandlerDriver p base l m' d' b' id xs code t h → Policy (HandlerTrace h)
  | .ping, c, c' =>
    OnPing.RISCV64.dispatchPolicy p base l d d' (pingInput l m d id) (pingInput l m' d' id) (⟨24,.bytes id :: xs⟩ : OnPing.Table) code s t c c'
  | .pong, c, c' =>
    OnPong.RISCV64.dispatchPolicy p base l (pongInput l m b id xs) (pongInput l m' b' id xs) d d' code s t c c'
  | .findNode, c, c' =>
    OnFindNode.RISCV64.dispatchPolicy p base l (findInput d b id xs) (findInput d' b' id xs) d d' code s t c c'
  | .nodes, c, c' =>
    OnNodes.RISCV64.dispatchPolicy p base l (nodesInput l m d b id xs) (nodesInput l m' d' b' id xs) d d' code s t c c'
  | .talkReq, c, c' =>
    OnTalkReq.RISCV64.dispatchPolicy p base l d d' (nativeBytes id) code s t c c'

theorem checked_policy (c : HandlerDriver p base l m d b id xs code s h) (c' : HandlerDriver p base l m' d' b' id xs code t h) :
    (handlerPolicy p base l m m' d d' b b' id xs code s t h c c').Checked
      (service p base l m d b id xs code s h c)
      (service p base l m' d' b' id xs code t h c') := by
  cases h
  · exact OnPing.RISCV64.policy_checked p base l d d' (pingInput l m d id) (pingInput l m' d' id) (⟨24,.bytes id :: xs⟩ : OnPing.Table) code s t c c'
  · exact OnPong.RISCV64.policy_checked p base l (pongInput l m b id xs) (pongInput l m' b' id xs) d d' code s t c c'
  · exact OnFindNode.RISCV64.policy_checked p base l (findInput d b id xs) (findInput d' b' id xs) d d' code s t c c'
  · exact OnNodes.RISCV64.policy_checked p base l (nodesInput l m d b id xs) (nodesInput l m' d' b' id xs) d d' code s t c c'
  · exact OnTalkReq.RISCV64.policy_checked p base l d d' (nativeBytes id) code s t c c'

end Discv5.HandleMessage.RISCV64
