import ImportedProofs.Discv5OnNodes.X86_64Extend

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

theorem increase_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .increase s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .increase) s
      (Inv l i d code initial (if (chosen i).seen.toNat + 1 < limit (chosen i) (reported i) then .extend else .retire)) := by
  obtain ⟨h,data,req,limitReg⟩ := w
  have prior := data.1.choose_spec.1
  have area : SendMessage.Within (Crypto.Baseline.Region.mk (requestPtr l i + 137#64) 1) l.stateArea :=
    request_cell o.before.valid prior.selected (off := 137) (width := 1) (by decide) (by decide)
  let a := (seenState initial.rip (chosen i).seen s)
  let b := (increment initial.rip (chosen i).seen (seenState initial.rip (chosen i).seen s))
  let t := (setSeenState initial.rip (requestPtr l i + 137#64) (num ((chosen i).seen.toNat + 1)) (increment initial.rip (chosen i).seen (seenState initial.rip (chosen i).seen s)))
  obtain ⟨pa,curA⟩ := seen_run o.entry (h.cursor o guard) (congrArg (· + 137#64) req) data.2.1
  have left : a.regs.rcx = ((chosen i).seen.zeroExtend 64) := rfl
  obtain ⟨pb,curB⟩ := increment_run o.entry curA left
  have step := (travel_seen initial.rip (chosen i).seen s).trans (travel_increment initial.rip (chosen i).seen a)
  have pin := step.pins h curB.pc
  have loc : b.regs.rbx = (requestPtr l i) := req
  have val : b.regs.rcx = (num ((chosen i).seen.toNat + 1)) := received (chosen i)
  obtain ⟨pc,curC⟩ := setSeen_run o.entry curB (congrArg (· + 137#64) loc)
    val (free_store o area)
  obtain ⟨patch,pins⟩ := edit1 o (num ((chosen i).seen.toNat + 1)) (sitePC initial.rip 85) area pin
  have left' : t.regs.rcx = (num ((chosen i).seen.toNat + 1)) := val
  have right : t.regs.rax = (num (limit (chosen i) (reported i))) := limitReg
  have small : (num ((chosen i).seen.toNat + 1)).toNat < 2^32 := by
    have := (chosen i).seen.isLt
    rw [num_nat (by omega)]; omega
  have bound : (num (limit (chosen i) (reported i))).toNat < 2^32 := by
    have := (limit_range (chosen i) (reported i)).2
    rw [num_nat (by omega)]; omega
  obtain ⟨pd,last⟩ := needMore_run o.entry curC left' right small bound (o.valid _)
  have final := (travel_needMore initial.rip (num ((chosen i).seen.toNat + 1)) (num (limit (chosen i) (reported i))) t).pins pins last.pc
  have done := data.increased (record_views t) patch
  apply local_step (pa.append (pb.append (pc.append pd))) (by intro e; cases e)
  have upper := (limit_range (chosen i) (reported i)).2
  have lower := (chosen i).seen.isLt
  have compare : (num ((chosen i).seen.toNat + 1)).toNat < (num (limit (chosen i) (reported i))).toNat ↔
      (chosen i).seen.toNat + 1 < limit (chosen i) (reported i) :=
    by rw [num_nat (by omega),num_nat (by omega)]
  unfold needMoreNext at final
  simp only [decide_eq_true_eq,compare] at final
  split
  · rename_i more
    rw [if_pos more] at final
    exact ⟨final,done,req,if_pos more⟩
  · rename_i full
    rw [if_neg full] at final
    exact ⟨final,done,req,if_neg full⟩

end Discv5.OnNodes.X86_64
