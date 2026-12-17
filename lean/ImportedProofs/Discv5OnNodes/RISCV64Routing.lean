import ImportedProofs.Discv5OnNodes.DecideTable
import ImportedProofs.Discv5OnNodes.RISCV64AtRecord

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

variable {c : Driver p base l i d code initial}

variable {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l i d' code other}

theorem Entry.table_at (g : Entry c)
    (prior : Context l i d code p initial (.visit j x) s)
    (call : Handoff p base l code initial s u (childPC base .nodes_record) (sitePC base 93)) :
    RoutingAgreement ((reader p u).table l.scratch.base)
      (tableBefore ((reader p initial).table l.scratch.base)
        (sought (reader p initial) (ramView p initial) l i) i.query j) := by
  obtain ⟨_,_,loop,_,source⟩ := prior
  have kept := source.keep loop (record_views p u) call.setup.same
  exact kept.routing _ (record_views p initial) (g.rows loop.selected).1

theorem routing_public {a b : NodeAdd.Table} (h : RoutingAgreement a b) :
    OnAddNode.RISCV64.PublicTable a b := by
  refine ⟨h.localId,h.policy,h.now,h.nextRefresh,?_⟩
  intro j fit
  have row : slotKey (a.slots j) = slotKey (b.slots j) := h.rows j fit
  have bucket := congrArg NodeAdd.Slot.bucket row
  have sequence := congrArg NodeAdd.Slot.sequence row
  have added := congrArg NodeAdd.Slot.added row
  have endpoint := congrArg NodeAdd.Slot.endpoint row
  exact ⟨h.members.marker j fit,bucket,sequence,added,endpoint,h.members.id j fit⟩

end Discv5.OnNodes.RISCV64
