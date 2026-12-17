import ImportedProofs.Discv5NodesRecord.X86_64Returned
import ImportedProofs.Discv5OnNodes.X86_64Publish
import ImportedProofs.Discv5OnNodes.ActionView
import ImportedProofs.Discv5OnNodes.X86_64PassA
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

theorem record_views (s : Cpu) : Views (reader s) (byteView s.mem) :=
  ⟨rfl,fun a => byteView_read64 s.mem a⟩

theorem visit_queue (valid : l.Valid d) (core : Core (byteView s.mem) l d)
    {e : NodesRecord.X86_64.Entry (visitLayout l i j x) s image}
    (account : NodesRecord.X86_64.Accounted e t) :
    Appended l d.used (nextUsed d.used (NodesRecord.X86_64.expected e).action) (byteView s.mem) (byteView t.mem) := by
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
    have step : Appended l d.used d.used (byteView s.mem) (byteView start.mem) :=
      queue.same ⟨v,prior⟩
    have atStart := (record_views s).used valid core i j x
    rw [atStart] at used eq
    have call := emit_append (r := r) v entry buf cap used step.endAt result
    rw [eq]
    exact (step.trans call).trans (call.endAt.same ⟨v,kept⟩)

end Discv5.OnNodes.X86_64
