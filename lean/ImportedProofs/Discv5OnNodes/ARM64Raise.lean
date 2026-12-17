import ImportedProofs.Discv5OnNodes.ARM64Extend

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

theorem increase_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .increase s) (guard : Guard initial s)
    (read : s.mem.canRead (requestPtr l i + 137#64) 1 = true)
    (write : s.mem.canWrite (requestPtr l i + 137#64) 1 = true) :
    Total (Step c) (Audit c) (.body .increase) s
      (Inv l i d code initial (if (chosen i).seen.toNat + 1 < limit (chosen i) (reported i) then .extend else .retire)) := by
  obtain ⟨h,data,req,limitReg⟩ := w
  have prior := data.1.choose_spec.1
  have area : SendMessage.Within (Crypto.Baseline.Region.mk (requestPtr l i + 137#64) 1) l.stateArea :=
    request_cell o.before.valid prior.selected (off := 137) (width := 1) (by decide) (by decide)
  let a := (seenState initial.pc (chosen i).seen s)
  let b := (increment initial.pc (chosen i).seen (seenState initial.pc (chosen i).seen s))
  let t := (setSeenState initial.pc (requestPtr l i + 137#64) ((num ((chosen i).seen.toNat + 1)).truncate 8) (increment initial.pc (chosen i).seen (seenState initial.pc (chosen i).seen s)))
  obtain ⟨pa,curA⟩ := seen_run o.entry (h.cursor o guard) (congrArg (· + 137#64) req) data.2.1 read
  have left : a.readReg64 (.gpr 10) = ((chosen i).seen.zeroExtend 64) := rfl
  obtain ⟨pb,curB⟩ := increment_run o.entry curA left
  have step := (travel_seen initial.pc (chosen i).seen s).trans (travel_increment initial.pc (chosen i).seen a)
  have pin := step.pins h curB.pc
  have loc : b.readReg64 (.gpr 19) = (requestPtr l i) := req
  have val : b.readReg64 (.gpr 10) = (num ((chosen i).seen.toNat + 1)) := received (chosen i)
  have free := free_store o area 0 (by decide)
  rw [num,BitVec.add_zero] at free
  obtain ⟨pc,curC⟩ := setSeen_run o.entry curB (congrArg (· + 137#64) loc)
    (congrArg (fun w : Word => w.truncate 8) val) write free
  obtain ⟨patch,pins⟩ := edit1 o (num ((chosen i).seen.toNat + 1)) (sitePC initial.pc 101) area pin
  have left' : t.readReg64 (.gpr 10) = (num ((chosen i).seen.toNat + 1)) := val
  have right : t.readReg64 (.gpr 9) = (num (limit (chosen i) (reported i))) := limitReg
  have small : (num ((chosen i).seen.toNat + 1)).toNat < 2^32 := by
    have := (chosen i).seen.isLt
    rw [num_nat (by omega)]; omega
  have bound : (num (limit (chosen i) (reported i))).toNat < 2^32 := by
    have := (limit_range (chosen i) (reported i)).2
    rw [num_nat (by omega)]; omega
  obtain ⟨pd,last⟩ := needMore_run o.entry curC left' right small bound
  have final := (travel_needMore initial.pc (num ((chosen i).seen.toNat + 1)) (num (limit (chosen i) (reported i))) t).pins pins last.pc
  have done := data.increased (record_views t) patch
  apply local_step (pa.append (pb.append (pc.append pd))) (by intro e; cases e)
  have upper := (limit_range (chosen i) (reported i)).2
  have lower := (chosen i).seen.isLt
  have compare : (num ((chosen i).seen.toNat + 1)).toNat < (num (limit (chosen i) (reported i))).toNat ↔
      (chosen i).seen.toNat + 1 < limit (chosen i) (reported i) :=
    by rw [num_nat (by omega),num_nat (by omega)]
  unfold needMoreNext at final
  simp only [compare] at final
  split
  · rename_i more
    rw [if_pos more] at final
    exact ⟨final,done,req,if_pos more⟩
  · rename_i full
    rw [if_neg full] at final
    exact ⟨final,done,req,if_neg full⟩

end Discv5.OnNodes.ARM64
