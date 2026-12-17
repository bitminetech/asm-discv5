import ImportedProofs.Discv5OnNodes.DecideTable
import ImportedProofs.Discv5OnNodes.X86_64AtRecord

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

variable {c : Driver l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : Cpu}
variable {c' : Driver l i d' code other}

theorem Entry.table_at (g : Entry auth c)
    (prior : Context l i d code initial (.visit j x) s)
    (call : Handoff l code initial s u (childPC initial.rip .nodes_record) (sitePC initial.rip 70)) :
    RoutingAgreement ((reader u).table l.scratch.base)
      (tableBefore ((reader initial).table l.scratch.base)
        (sought (reader initial) (byteView initial.mem) l i) i.query j) := by
  obtain ⟨_,_,loop,_,source⟩ := prior
  have kept := source.keep loop (record_views u) call.setup.same
  exact kept.routing _ (record_views initial) (g.rows loop.selected).1

theorem routing_public {a b : NodeAdd.Table} (h : RoutingAgreement a b) :
    OnAddNode.X86_64.PublicTable a b := by
  refine ⟨h.localId,h.policy,h.now,h.nextRefresh,?_⟩
  intro j fit
  have row : slotKey (a.slots j) = slotKey (b.slots j) := h.rows j fit
  have bucket := congrArg NodeAdd.Slot.bucket row
  have sequence := congrArg NodeAdd.Slot.sequence row
  have added := congrArg NodeAdd.Slot.added row
  have endpoint := congrArg NodeAdd.Slot.endpoint row
  exact ⟨h.members.marker j fit,bucket,sequence,added,endpoint,h.members.id j fit⟩

end Discv5.OnNodes.X86_64
