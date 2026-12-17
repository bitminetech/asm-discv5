import ImportedProofs.Discv5OnPong.Space
import Proofs.Discv5OnPongARM64Newer
import Equal.Discv5MsgFieldARM64
import Equal.Discv5ItemUIntARM64
import Equal.Discv5LoadBEARM64
import Equal.Discv5RequestMatchARM64
import Equal.Discv5ActionARM64
import Equal.Discv5CopyARM64
import Equal.Discv5RequestEndARM64
import Equal.Discv5NodeFindARM64
import Equal.Discv5RequestStartARM64
namespace Discv5.OnPong.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

structure Links : Prop where
  field : Discv5.Requirements.MsgField.ARM64.Expected
  item : Discv5.ItemUInt.ARM64.EqualStatement
  load : Discv5.LoadBE.ARM64.EqualStatement
  lookup : Equal Discv5.RequestMatch.ARM64.requirements
  action : Equal Discv5.Action.ARM64.requirements
  copy : Equal Discv5.Copy.ARM64.requirements
  finish : Equal Discv5.RequestEnd.ARM64.requirements
  find : Equal Discv5.NodeFind.ARM64.requirements
  start : Equal Discv5.RequestStart.ARM64.requirements
  targets : ∀ k : Site, linkedCall k = true

theorem links : Links :=
  ⟨ARM64.discv5_msg_field.equal,ARM64.discv5_item_uint.equal,
    ARM64.discv5_load_be.equal,
    ARM64.discv5_request_match.equal,
    ARM64.discv5_action.equal,
    ARM64.discv5_copy.equal,
    ARM64.discv5_request_end.equal,
    ARM64.discv5_node_find.equal,
    ARM64.discv5_request_start.equal,
    every_call_linked⟩

end Discv5.OnPong.ARM64
