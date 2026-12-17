import ImportedProofs.Discv5OnNodes.ARM64Cap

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

theorem select_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .select s) (guard : Guard initial s)
    (read : s.mem.canRead (requestPtr l i + 126#64) 1 = true) :
    Total (Step c) (Audit c) (.body .select) s
      (Inv l i d code initial (if (chosen i).purpose = 1 then .activate else .prepare)) := by
  obtain ⟨h,clean,sel,count,root,value⟩ := w
  have details := (o.before.keep clean).routing.details _ sel.index
  let a := selectRequestState initial.pc s
  let b := purposeState initial.pc (chosen i).purpose a
  obtain ⟨pa,ca⟩ := selectRequest_run o.entry (h.cursor o guard)
  have first := travel_selectRequest initial.pc s
  have ptr : a.readReg64 (.gpr 19) = requestPtr l i := value
  obtain ⟨pb,cb⟩ := purpose_run o.entry ca (congrArg (· + 126#64) ptr) details.purpose read
  have arg : b.readReg64 (.gpr 9) = (chosen i).purpose.zeroExtend 64 := rfl
  obtain ⟨pc,cc⟩ := forLookup_run o.entry cb arg
  have prev := first.trans (travel_purpose initial.pc (chosen i).purpose a)
  have step := prev.trans (travel_forLookup initial.pc (chosen i).purpose b)
  have pins := step.pins h cc.pc
  apply local_step ((pa.append pb).append pc) (by intro e; cases e)
  split
  · rename_i lookup
    have pick : forLookupTarget (chosen i).purpose = 40 := by rw [lookup]; rfl
    rw [pick] at pins
    exact ⟨pins,clean,sel,count,
      root,
      value,
      lookup,rfl⟩
  · rename_i other
    have pick : forLookupTarget (chosen i).purpose = 53 := by
      simp [forLookupTarget,forLookupJump]
      exact other
    have none : lookupAddr l i = 0#64 := by
      unfold lookupAddr selected selectLookup
      rw [if_neg (fun h => other h.1)]; rfl
    rw [pick] at pins
    refine ⟨pins,clean,sel,count,
      root,
      value,?_⟩
    rw [none]
    rfl

end Discv5.OnNodes.ARM64
