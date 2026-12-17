import ImportedProofs.Discv5NodesRecord.ARM64Returned
import ImportedProofs.Discv5OnNodes.ARM64Publish
import ImportedProofs.Discv5OnNodes.ActionView
import ImportedProofs.Discv5OnNodes.ARM64PassA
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

theorem record_views (s : State) : Views (reader s) s.mem :=
  ⟨rfl,fun _ => rfl⟩

theorem visit_queue (valid : l.Valid d) (core : Core s.mem l d)
    {e : NodesRecord.ARM64.Entry (visitLayout l i j x) s image}
    (account : NodesRecord.ARM64.Accounted e t) :
    Appended l d.used (nextUsed d.used (NodesRecord.ARM64.expected e).action) s.mem t.mem := by
  have queue := queue_at valid core
  have v := valid.actions.1
  rcases account with ⟨empty,same⟩ | ⟨desc,r,history,action,accepted,eq,receipt⟩
  · rw [empty]
    exact queue.same ⟨v,same⟩
  rw [← nextUsed_view d.used eq]
  cases history with
  | absent | known =>
    obtain ⟨empty,same⟩ := receipt
    rw [empty]
    exact queue.same ⟨v,same⟩
  | fresh =>
    obtain ⟨start,b,⟨entry,done⟩,prior,identity,result,buf,cap,used,eq,kept⟩ := receipt
    have step : Appended l d.used d.used s.mem start.mem :=
      queue.same ⟨v,prior⟩
    have atStart := (record_views s).used valid core i j x
    rw [atStart] at used eq
    have call := emit_append (r := r) v entry buf cap used step.endAt result
    rw [eq]
    exact (step.trans call).trans (call.endAt.same ⟨v,kept⟩)

end Discv5.OnNodes.ARM64
