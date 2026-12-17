import ImportedProofs.Discv5OnPong.Space
import Proofs.Discv5OnPongX86_64Payload
import Equal.Discv5MsgFieldX86_64
import Equal.Discv5ItemUIntX86_64
import Equal.Discv5LoadBEX86_64
import Equal.Discv5RequestMatchX86_64
import Equal.Discv5ActionX86_64
import Equal.Discv5CopyX86_64
import Equal.Discv5RequestEndX86_64
import Equal.Discv5NodeFindX86_64
import Equal.Discv5RequestStartX86_64
namespace Discv5.OnPong.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

structure Links : Prop where
  field : Discv5.Requirements.MsgField.X86_64.Expected
  item : Discv5.ItemUInt.X86_64.EqualStatement
  load : Discv5.LoadBE.X86_64.EqualStatement
  lookup : Equal Discv5.RequestMatch.X86_64.requirements
  action : Equal Discv5.Action.X86_64.requirements
  copy : Equal Discv5.Copy.X86_64.requirements
  finish : Equal Discv5.RequestEnd.X86_64.requirements
  find : Equal Discv5.NodeFind.X86_64.requirements
  start : Equal Discv5.RequestStart.X86_64.requirements
  targets : ∀ k : Site, callSiteMatches k = true

theorem links : Links :=
  ⟨X86_64.discv5_msg_field.equal,X86_64.discv5_item_uint.equal,
    X86_64.discv5_load_be.equal,
    X86_64.discv5_request_match.equal,
    X86_64.discv5_action.equal,
    X86_64.discv5_copy.equal,
    X86_64.discv5_request_end.equal,
    X86_64.discv5_node_find.equal,
    X86_64.discv5_request_start.equal,
    every_call_site_exact⟩

end Discv5.OnPong.X86_64
