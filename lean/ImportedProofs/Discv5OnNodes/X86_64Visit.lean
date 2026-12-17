import ImportedProofs.Discv5OnNodes.X86_64NativeUpdate
import ImportedProofs.Discv5OnNodes.X86_64Advance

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

open Reference.MsgField (subtreeRecords)

theorem x86_stage {a b : Arm64.Memory} (arch : l.isa = .x86_64) :
    StageStep l i j x a b := by
  intro arm
  cases arch.symm.trans arm

theorem visit_rule (o : Start l i d code initial)
    (hit : OnNodes.Child i.query j x)
    (w : Inv l i d code initial (.visit j x) s) (guard : Guard initial s)
    (access : RecordAccess l code (nodes_recordCall initial.rip s))
    (host : ∀ parsed : Parsed (visitLayout l i j x),
      Nonempty (NodesRecord.X86_64.VisitHost (visitLayout l i j x) (nodes_recordCall initial.rip s) c.image parsed)) :
    Total (Step c) (Audit auth c) (.visit j x) s (Inv l i d code initial (.again (j + subtreeRecords x))) := by
  obtain ⟨h,⟨amount,loop,prior,source⟩,row⟩ := w
  have call : Handoff l code initial s (nodes_recordCall initial.rip s) (childPC initial.rip .nodes_record) (sitePC initial.rip 70) :=
    visit_handoff o h
  have arg : RecordArgs l i j (nodes_recordCall initial.rip s) := visit_args row h
  have cursor := visit_cursor o row h
  have path := nodes_record_call o.entry (h.cursor o guard) (o.child _)
  rw [h.sp] at path
  generalize activation : nodes_recordCall initial.rip s = start at call arg cursor path access host
  have atCall := loop.keep (record_views start) call.setup.same
  obtain ⟨parsed,fields⟩ := atCall.sources.fields j x hit
  obtain ⟨services⟩ := host parsed
  let e := record_entry o.envelope atCall.space o.arch (loop.geom _ _ hit)
    call.toAtChild arg atCall.core atCall.sources fields services
  have ready : NodesRecord.X86_64.Interface e :=
    visit_interface o.envelope atCall.space atCall.core access
  obtain ⟨ys,t,run⟩ := visit_exists e ready
  refine ⟨⟨_,t,.visit e path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | visit entry alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have env : NodesRecord.X86_64.Interface entry :=
      visit_interface o.envelope atCall.space atCall.core access
    have out := visit_checked o.envelope atCall.space atCall.core env child
    obtain ⟨pins,regs,rest,append⟩ := out.next o loop call cursor hit
    have before := source.keep loop (record_views _) call.setup.same
    exact ⟨.visit call arg entry env child activation.symm,pins,⟨_,rest,prior.trans append,
      before.next atCall hit (record_views t')
        (request_unique entry.init (record_views _))
        (result := NodesRecord.X86_64.expected entry) rfl out.post out.lookup
        (child.applied out.post.same)
        (x86_stage o.arch)⟩,regs⟩

end Discv5.OnNodes.X86_64
