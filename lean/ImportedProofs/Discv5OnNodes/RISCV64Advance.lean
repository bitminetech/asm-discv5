import ImportedProofs.Discv5OnNodes.RISCV64Inspect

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

theorem advance_rule (_o : Start p base l i d code initial)
    (hit : OnNodes.Child i.query j x)
    (w : Inv p base l i d code initial (.advance j x) s) (guard : Guard p base initial s)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t ((OnPong.location l i.query j)+24#64)) :
    Total (Step c) (Audit c) (.body (.advance j)) s (Inv p base l i d code initial (.visit j x)) := by
  obtain ⟨h,scan,row⟩ := w
  have span : (ramView p s).read64 ((OnPong.location l i.query j)+24#64) = (num (subtreeRecords x)) :=
    scan.choose_spec.1.sources.spans j x hit
  obtain ⟨pathA,keptA⟩ := getChild_run guard h.pc row.index row.origin
  have start : Travel s (getChildState base (num j) (OnPong.origin l i.query) s) :=
    travel_getChild base (num j) (OnPong.origin l i.query) s
  have addr : (getChildState base (num j) (OnPong.origin l i.query) s).regs.get? .x22 = some (OnPong.location l i.query j) := by
    simp (disch := decide) only [getChildState,advanceData,read_put_other,read_put]
    rw [location_eq,BitVec.add_comm]
  have pinsA := start.pins h (advance_pc _ _ _ _)
  have guardA := Guard.follow guard keptA start.mem
  have raw : mappedBytes (view p s) ((OnPong.location l i.query j)+24#64) 8 = (num (subtreeRecords x)) := by
    rw [← view_word]; exact span
  have index : (getChildState base (num j) (OnPong.origin l i.query) s).regs.get? .x18 = some (num j) := by
    simp (disch := decide) only [getChildState,advanceData,read_put_other]
    exact row.index
  obtain ⟨pathB,_⟩ := childSpan_run guardA pinsA.pc addr
    (fun t k mem => read t (keptA.trans k) (mem.trans start.mem)) raw index
  have step := start.trans (travel_childSpan base (num (subtreeRecords x)) (num j) (getChildState base (num j) (OnPong.origin l i.query) s))
  have pins := step.pins h (advance_pc _ _ _ _)
  apply local_step (pathA.append pathB) (by intro e; cases e)
  refine ⟨pins,scan,⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩⟩
  · simp (disch := decide) only [childSpanState,getChildState,advanceData,read_put_other]
    exact row.request
  · simp (disch := decide) only [childSpanState,advanceData,read_put_other,read_put,num_add]
  · simp (disch := decide) only [childSpanState,getChildState,advanceData,read_put_other]
    exact row.limit
  · simp (disch := decide) only [childSpanState,getChildState,advanceData,read_put_other]
    exact row.origin
  · simp (disch := decide) only [childSpanState,getChildState,advanceData,read_put_other]
    exact row.lookup
  · simp (disch := decide) only [childSpanState,getChildState,advanceData,read_put_other]
    exact row.count
  · simp (disch := decide) only [childSpanState,advanceData,read_put_other]
    exact addr

end Discv5.OnNodes.RISCV64
