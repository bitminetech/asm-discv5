import ImportedProofs.Discv5OnNodes.ARM64Inspect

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

theorem advance_rule (o : Start l i d code initial)
    (hit : OnNodes.Child i.query j x)
    (w : Inv l i d code initial (.advance j x) s) (guard : Guard initial s)
    (read : s.mem.canRead ((OnPong.location l i.query j)+24#64) 8 = true) :
    Total (Step c) (Audit c) (.body (.advance j)) s (Inv l i d code initial (.visit j x)) := by
  obtain ⟨h,scan,row,flags⟩ := w
  have span : s.mem.read64 ((OnPong.location l i.query j)+24#64) = (num (subtreeRecords x)) :=
    scan.choose_spec.1.sources.spans j x hit
  obtain ⟨pathA,curA⟩ := getChild_run o.entry (h.cursor o guard)
  have start : Travel s (update s 24 (s.readReg64 (.gpr 22) + (s.readReg64 (.gpr 20) <<< 5)) (sitePC initial.pc 65)) :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have addr : (update s 24 (s.readReg64 (.gpr 22) + (s.readReg64 (.gpr 20) <<< 5)) (sitePC initial.pc 65)).readReg64 (.gpr 24) = (OnPong.location l i.query j) := by
    change s.readReg64 (.gpr 22) + (s.readReg64 (.gpr 20) <<< 5) = _
    rw [row.index,row.origin,location_eq]
  obtain ⟨pathB,curB⟩ := childSpan_run o.entry curA (congrArg (· + 24#64) addr) span read
  have step := start.trans (travel_childSpan initial.pc (num (subtreeRecords x)) (update s 24 (s.readReg64 (.gpr 22) + (s.readReg64 (.gpr 20) <<< 5)) (sitePC initial.pc 65)))
  have pins := step.pins h curB.pc
  apply local_step (pathA.append pathB) (by intro e; cases e)
  refine ⟨pins,scan,⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,flags⟩⟩
  · exact row.request
  · change s.readReg64 (.gpr 20) + (num (subtreeRecords x)) = _; rw [row.index,num_add]
  · exact row.limit
  · exact row.origin
  · exact row.lookup
  · exact row.count
  · exact addr

end Discv5.OnNodes.ARM64
