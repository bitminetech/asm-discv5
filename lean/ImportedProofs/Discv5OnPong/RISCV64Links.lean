import ImportedProofs.Discv5OnPong.Space
import Proofs.Discv5OnPongRISCV64Newer
import Equal.Discv5MsgFieldRISCV64
import Equal.Discv5ItemUIntRISCV64
import Equal.Discv5LoadBERISCV64
import Equal.Discv5RequestMatchRISCV64
import Equal.Discv5ActionRISCV64
import Equal.Discv5CopyRISCV64
import Equal.Discv5RequestEndRISCV64
import Equal.Discv5NodeFindRISCV64
import Equal.Discv5RequestStartRISCV64
namespace Discv5.OnPong.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

structure Links : Prop where
  field : Discv5.Requirements.MsgField.RISCV64.Expected
  item : Discv5.ItemUInt.RISCV64.EqualStatement
  load : Discv5.LoadBE.RISCV64.EqualStatement
  lookup : Equal Discv5.RequestMatch.RISCV64.requirements
  action : Equal Discv5.Action.RISCV64.requirements
  copy : Equal Discv5.Copy.RISCV64.requirements
  finish : Equal Discv5.RequestEnd.RISCV64.requirements
  find : Equal Discv5.NodeFind.RISCV64.requirements
  start : Equal Discv5.RequestStart.RISCV64.requirements
  targets : ∀ k ∈ sites, callSiteMatches k = true

theorem links : Links :=
  ⟨RISCV64.discv5_msg_field.equal,RISCV64.discv5_item_uint.equal,
    RISCV64.discv5_load_be.equal,
    RISCV64.discv5_request_match.equal,
    RISCV64.discv5_action.equal,
    RISCV64.discv5_copy.equal,
    RISCV64.discv5_request_end.equal,
    RISCV64.discv5_node_find.equal,
    RISCV64.discv5_request_start.equal,
    fun _ hit => every_call_site_exact hit⟩

end Discv5.OnPong.RISCV64
