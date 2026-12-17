import ImportedProofs.Discv5OnNodes.X86_64Edit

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

theorem retire_args (w : Inv l i d code initial .retire s) :
    EndArgs l (indexOf i) (request_endCall initial.rip s) := by
  obtain ⟨h,data,req,done⟩ := w
  exact ⟨h.work,req,rfl⟩

theorem retire_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .retire s) (guard : Guard initial s)
    (host : RequestEnd.X86_64.PongHost auth (c.retire s (request_endCall initial.rip s))) :
    Total (Step c) (Audit auth c) .retire s (Inv l i d code initial .afterEnd) := by
  have call : Handoff l code initial s (request_endCall initial.rip s) (childPC initial.rip .request_end) (sitePC initial.rip 86) :=
    retire_handoff o w.1
  have arg : EndArgs l (indexOf i) (request_endCall initial.rip s) := retire_args w
  obtain ⟨h,data,req,done⟩ := w
  have path := request_end_call o.entry (h.cursor o guard) (o.child _)
  rw [h.sp] at path
  have entry := end_entry o call arg data.1.choose_spec.1 host
  obtain ⟨ys,t,run⟩ := (links.finish.termination _ _ _ _ _ _ _ _ entry).1
  refine ⟨⟨_,t,.retire path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | retire alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    obtain ⟨pins,post,_⟩ := end_post call entry child
    exact ⟨.retire call arg entry child rfl,pins,.ended data done call.setup.same post⟩

theorem afterEnd_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .afterEnd s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .afterEnd) s (Inv l i d code initial .leave) := by
  obtain ⟨h,done⟩ := w
  obtain ⟨path,cursor⟩ := afterEnd_run o.entry (h.cursor o guard) (o.valid _)
  have step := travel_afterEnd initial.rip s
  have pins := step.pins h cursor.pc
  exact local_step path (by intro e; cases e) ⟨pins,done⟩

end Discv5.OnNodes.X86_64
