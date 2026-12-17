import ImportedProofs.Discv5OnNodes.ARM64StageStep
import ImportedProofs.Discv5OnNodes.ARM64NativeUpdate
import ImportedProofs.Discv5OnNodes.ARM64Advance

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

variable {c : Driver l i d code initial}

open Reference.MsgField (subtreeRecords)

theorem visit_rule (o : Start l i d code initial)
    (hit : OnNodes.Child i.query j x)
    (w : Inv l i d code initial (.visit j x) s) (guard : Guard initial s)
    (access : RecordAccess l code (nodes_recordCall initial.pc s))
    (host : ∀ parsed : Parsed (visitLayout l i j x),
      Nonempty (NodesRecord.ARM64.VisitHost (visitLayout l i j x) (nodes_recordCall initial.pc s) c.image parsed)) :
    Total (Step c) (Audit c) (.visit j x) s (Inv l i d code initial (.again (j + subtreeRecords x))) := by
  obtain ⟨h,⟨amount,loop,prior,source⟩,row⟩ := w
  have call : Handoff l code initial s (nodes_recordCall initial.pc s) (childPC initial.pc .nodes_record) (sitePC initial.pc 72) :=
    visit_handoff h
  have arg : RecordArgs l i j (nodes_recordCall initial.pc s) := visit_args row h
  have cursor := visit_cursor row h
  have path := nodes_record_call o.entry (h.cursor o guard)
  have atCall := loop.keep (record_views (nodes_recordCall initial.pc s)) call.setup.same
  obtain ⟨parsed,fields⟩ := atCall.sources.fields j x hit
  obtain ⟨services⟩ := host parsed
  let e := record_entry atCall.space o.arch (loop.geom _ _ hit)
    call.toAtChild arg atCall.core atCall.sources fields services
  have ready : NodesRecord.ARM64.Interface e :=
    visit_interface o.envelope atCall.space atCall.core access
  obtain ⟨ys,t,run⟩ := visit_exists e ready
  refine ⟨⟨_,t,.visit e path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | visit entry alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have env : NodesRecord.ARM64.Interface entry :=
      visit_interface o.envelope atCall.space atCall.core access
    have out := visit_checked o.envelope atCall.space atCall.core env child
    obtain ⟨pins,regs,rest,append⟩ := out.next loop call cursor hit
    have before := source.keep loop (record_views (nodes_recordCall initial.pc s)) call.setup.same
    exact ⟨.visit call arg entry env child rfl,pins,⟨_,rest,prior.trans append,
      before.next atCall hit (record_views t')
        (request_unique entry.init (record_views (nodes_recordCall initial.pc s)))
        (result := NodesRecord.ARM64.expected entry) rfl out.post out.lookup
        (child.applied out.post.same)
        (fun _ => child.staging)⟩,regs⟩

end Discv5.OnNodes.ARM64
