import ImportedProofs.Discv5OnNodes.ARM64Tests

noncomputable section
namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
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

open OnAddNode.ARM64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : NodesRecord.ARM64.Binding} {x : Item}

structure Links : Prop where
  field : Discv5.Requirements.MsgField.ARM64.Expected
  item : Discv5.ItemUInt.ARM64.EqualStatement
  load : Discv5.LoadBE.ARM64.EqualStatement
  lookup : Equal Discv5.RequestMatch.ARM64.requirements
  recordCall : Equal Discv5.NodesRecord.ARM64.requirements
  finish : Equal Discv5.RequestEnd.ARM64.requirements
  targets : ∀ k : Site, linkedCall k = true

theorem links : Links :=
  ⟨ARM64.discv5_msg_field.equal,ARM64.discv5_item_uint.equal,
    ARM64.discv5_load_be.equal,
    ARM64.discv5_request_match.equal,
    ARM64.discv5_nodes_record.equal,
    ARM64.discv5_request_end.equal,
    every_call_linked⟩

end Discv5.OnNodes.ARM64
