import ImportedProofs.Discv5OnNodes.RISCV64Tests

noncomputable section
namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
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

open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.RISCV64.LinkedImage} {x : Item}

structure Links : Prop where
  field : Discv5.Requirements.MsgField.RISCV64.Expected
  item : Discv5.ItemUInt.RISCV64.EqualStatement
  load : Discv5.LoadBE.RISCV64.EqualStatement
  lookup : Equal Discv5.RequestMatch.RISCV64.requirements
  recordCall : Equal Discv5.NodesRecord.RISCV64.requirements
  finish : Equal Discv5.RequestEnd.RISCV64.requirements
  targets : ∀ k ∈ sites, callSiteMatches k = true

theorem links : Links :=
  ⟨RISCV64.discv5_msg_field.equal,RISCV64.discv5_item_uint.equal,
    RISCV64.discv5_load_be.equal,
    RISCV64.discv5_request_match.equal,
    RISCV64.discv5_nodes_record.equal,
    RISCV64.discv5_request_end.equal,
    fun _ hit => every_call_site_exact hit⟩

end Discv5.OnNodes.RISCV64
