import ImportedProofs.Discv5OnNodes.Tally
import ImportedProofs.Discv5OnNodes.ARM64Visit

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

theorem known_rule (o : Start l i d code initial)
    (test : (chosen i).total = 0)
    (w : Inv l i d code initial .known s) (guard : Guard initial s)
    (read : s.mem.canRead (requestPtr l i + 138#64) 1 = true) :
    Total (Step c) (Audit c) (.body .known) s (Inv l i d code initial .setLimit) := by
  obtain ⟨h,scan,req,count⟩ := w
  obtain ⟨pathA,cur⟩ := oldTotal_run o.entry (h.cursor o guard)
    (congrArg (· + 138#64) req) scan.details.total read
  have prev := travel_oldTotal initial.pc (chosen i).total s
  have value : (oldTotalState initial.pc (chosen i).total s).readReg64 (.gpr 9) =
      (chosen i).total.zeroExtend 64 := rfl
  obtain ⟨pathB,cursor⟩ := knownTotal_run o.entry cur value
  have step := prev.trans (travel_knownTotal initial.pc (chosen i).total (oldTotalState initial.pc (chosen i).total s))
  have pins := step.pins h cursor.pc
  have pick : knownTotalTarget (chosen i).total = 91 := by
    rw [test]; rfl
  rw [pick] at pins
  apply local_step (pathA.append pathB) (by intro e; cases e)
  exact ⟨pins,scan,req,
    count,test⟩

theorem hasTotal_rule (o : Start l i d code initial)
    (test : ¬ ((chosen i).total = 0))
    (w : Inv l i d code initial .known s) (guard : Guard initial s)
    (read : s.mem.canRead (requestPtr l i + 138#64) 1 = true) :
    Total (Step c) (Audit c) (.body .known) s (Inv l i d code initial .increase) := by
  obtain ⟨h,scan,req,count⟩ := w
  obtain ⟨pathA,cur⟩ := oldTotal_run o.entry (h.cursor o guard)
    (congrArg (· + 138#64) req) scan.details.total read
  have prev := travel_oldTotal initial.pc (chosen i).total s
  have value : (oldTotalState initial.pc (chosen i).total s).readReg64 (.gpr 9) =
      (chosen i).total.zeroExtend 64 := rfl
  obtain ⟨pathB,cursor⟩ := knownTotal_run o.entry cur value
  have step := prev.trans (travel_knownTotal initial.pc (chosen i).total (oldTotalState initial.pc (chosen i).total s))
  have pins := step.pins h cursor.pc
  have pick : knownTotalTarget (chosen i).total = 98 := by
    simp [knownTotalTarget]; exact test
  rw [pick] at pins
  apply local_step (pathA.append pathB) (by intro e; cases e)
  exact ⟨pins,scan.known test,req,
    saved_limit test _⟩

end Discv5.OnNodes.ARM64
