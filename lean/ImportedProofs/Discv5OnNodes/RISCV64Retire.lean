import ImportedProofs.Discv5OnNodes.RISCV64Edit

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

theorem retire_args :
    EndArgs l (indexOf i) (request_endCall s base l.scratch.base (record l (indexOf i)).base) := by
  constructor <;> simp (disch := decide) only [request_endCall,called,advanceData,read_put_other,read_put]
  rfl

theorem retire_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .retire s) (guard : Guard p base initial s)
    (host : RequestEnd.RISCV64.PongHost (c.retire s (request_endCall s base l.scratch.base (record l (indexOf i)).base))) :
    Total (Step c) (Audit c) .retire s (Inv p base l i d code initial .afterEnd) := by
  have call : Handoff p base l code initial s (request_endCall s base l.scratch.base (record l (indexOf i)).base) (childPC base .request_end) (sitePC base 110) :=
    retire_handoff w.1
  have arg : EndArgs l (indexOf i) (request_endCall s base l.scratch.base (record l (indexOf i)).base) := retire_args
  obtain ⟨h,data,req,done⟩ := w
  have path := (request_end_call guard h.pc h.work req (o.aligned _)).1
  have entry := end_entry o call arg data.1.choose_spec.1 host
  obtain ⟨ys,t,run⟩ := (links.finish.termination _ _ _ _ _ _ _ _ _ entry).1
  refine ⟨⟨_,t,.retire path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | retire alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    obtain ⟨pins,post,_⟩ := end_post call entry child
    exact ⟨.retire call arg entry child rfl,pins,.ended data done call.setup.same post⟩

theorem afterEnd_rule (_o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .afterEnd s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .afterEnd) s (Inv p base l i d code initial .leave) := by
  obtain ⟨h,done⟩ := w
  obtain ⟨path,_⟩ := afterEnd_run guard h.pc
  have step := travel_afterEnd base s
  have pins := step.pins h (branch_pc _ _)
  exact local_step path (by intro e; cases e) ⟨pins,done⟩

end Discv5.OnNodes.RISCV64
