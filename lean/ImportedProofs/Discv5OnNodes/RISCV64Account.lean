import ImportedProofs.Discv5NodesRecord.RISCV64Returned
import ImportedProofs.Discv5OnNodes.RISCV64Publish
import ImportedProofs.Discv5OnNodes.ActionView
import ImportedProofs.Discv5OnNodes.RISCV64PassA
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

theorem record_views (p : Placement) (s : Machine) : Views (reader p s) (ramView p s) :=
  ⟨rfl,fun a => (view_word p s a).symm⟩

theorem visit_queue (valid : l.Valid d) (core : Core (ramView p s) l d)
    {e : NodesRecord.RISCV64.Entry (visitLayout l i j x) p base s image}
    (account : NodesRecord.RISCV64.Accounted e t) :
    Appended l d.used (nextUsed d.used (NodesRecord.RISCV64.expected e).action) (ramView p s) (ramView p t) := by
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
    obtain ⟨start,b,⟨entry,cache,done⟩,prior,identity,result,buf,cap,used,eq,kept⟩ := receipt
    have step : Appended l d.used d.used (ramView p s) (ramView p start) :=
      queue.same ⟨v,prior⟩
    have atStart := (record_views p s).used valid core i j x
    rw [atStart] at used eq
    have call := emit_append (r := r) v e.valid cache entry buf cap used step.endAt result
    rw [eq]
    exact (step.trans call).trans (call.endAt.same ⟨v,kept⟩)

end Discv5.OnNodes.RISCV64
