import ImportedProofs.Discv5OnNodes.X86_64Tests

noncomputable section
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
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

open Bucket.X86_64 (read_write_word)

open OnAddNode.X86_64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.X86_64.LinkLayout} {x : Item}

structure Links : Prop where
  field : Discv5.Requirements.MsgField.X86_64.Expected
  item : Discv5.ItemUInt.X86_64.EqualStatement
  load : Discv5.LoadBE.X86_64.EqualStatement
  lookup : Equal Discv5.RequestMatch.X86_64.requirements
  recordCall : Equal Discv5.NodesRecord.X86_64.requirements
  finish : Equal Discv5.RequestEnd.X86_64.requirements
  targets : ∀ k : Site, callSiteMatches k = true

theorem links : Links :=
  ⟨X86_64.discv5_msg_field.equal,X86_64.discv5_item_uint.equal,
    X86_64.discv5_load_be.equal,
    X86_64.discv5_request_match.equal,
    X86_64.discv5_nodes_record.equal,
    X86_64.discv5_request_end.equal,
    every_call_site_exact⟩

end Discv5.OnNodes.X86_64
