import ImportedProofs.Discv5OnNodes.RISCV64NativeUpdate
import ImportedProofs.Discv5OnNodes.RISCV64Advance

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

open Reference.MsgField (subtreeRecords)

theorem visit_rule (o : Start p base l i d code initial)
    (hit : OnNodes.Child i.query j x)
    (w : Inv p base l i d code initial (.visit j x) s) (guard : Guard p base initial s)
    (access : RecordAccess l code p (childPC base .nodes_record) (nodes_recordCall s base l.scratch.base (OnPong.location l i.query j) (record l (indexOf i)).base (lookupAddr l i)))
    (host : ∀ parsed : Parsed (visitLayout l i j x),
      Nonempty (NodesRecord.RISCV64.VisitHost (visitLayout l i j x) p (nodes_recordCall s base l.scratch.base (OnPong.location l i.query j) (record l (indexOf i)).base (lookupAddr l i)) (childPC base .nodes_record) c.image parsed)) :
    Total (Step c) (Audit c) (.visit j x) s (Inv p base l i d code initial (.again (j + subtreeRecords x))) := by
  obtain ⟨h,⟨amount,loop,prior,source⟩,row⟩ := w
  have call : Handoff p base l code initial s (nodes_recordCall s base l.scratch.base (OnPong.location l i.query j) (record l (indexOf i)).base (lookupAddr l i)) (childPC base .nodes_record) (sitePC base 93) :=
    visit_handoff _ _ _ h
  have arg : RecordArgs l i j (nodes_recordCall s base l.scratch.base (OnPong.location l i.query j) (record l (indexOf i)).base (lookupAddr l i)) := visit_args l i j s base
  have cursor := visit_cursor row h
  have path := (nodes_record_call guard h.pc h.work row.item row.request row.lookup (o.aligned _)).1
  have atCall := loop.keep (record_views p (nodes_recordCall s base l.scratch.base (OnPong.location l i.query j) (record l (indexOf i)).base (lookupAddr l i))) call.setup.same
  obtain ⟨parsed,fields⟩ := atCall.sources.fields j x hit
  obtain ⟨services⟩ := host parsed
  let e := record_entry o.envelope atCall.space o.linear o.arch (loop.geom _ _ hit)
    call.toAtChild call.pc arg atCall.core atCall.sources fields services
  have ready : NodesRecord.RISCV64.Interface e :=
    visit_interface o.envelope atCall.space o.linear atCall.core access
  obtain ⟨ys,t,run⟩ := visit_exists e ready
  refine ⟨⟨_,t,.visit e path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | visit entry alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have env : NodesRecord.RISCV64.Interface entry :=
      visit_interface o.envelope atCall.space o.linear atCall.core access
    have out := visit_checked o.envelope atCall.space o.linear atCall.core env child
    obtain ⟨pins,regs,rest,append⟩ := out.next loop call cursor hit
    have before := source.keep loop (record_views p (nodes_recordCall s base l.scratch.base (OnPong.location l i.query j) (record l (indexOf i)).base (lookupAddr l i))) call.setup.same
    exact ⟨.visit call arg entry env child rfl,pins,⟨_,rest,prior.trans append,
      before.next atCall hit (record_views p t')
        (request_unique entry.init (record_views p (nodes_recordCall s base l.scratch.base (OnPong.location l i.query j) (record l (indexOf i)).base (lookupAddr l i))))
        (result := NodesRecord.RISCV64.expected entry) rfl out.post out.lookup
        (child.applied out.post.same)
        (by intro arm; have eq := o.arch.symm.trans arm; cases eq)⟩,regs⟩

end Discv5.OnNodes.RISCV64
