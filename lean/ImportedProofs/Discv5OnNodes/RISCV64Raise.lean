import ImportedProofs.Discv5OnNodes.RISCV64Extend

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

def incremented (p : Placement) (base : Address) (l : Layout) (i : Input) (s : Machine) :=
  (setSeenState p base (requestPtr l i) (num ((chosen i).seen.toNat + 1)) (countState base ((chosen i).seen.zeroExtend 64) (seenState base ((chosen i).seen.zeroExtend 64) s)))

theorem increase_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .increase s) (guard : Guard p base initial s)
    (read : ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (requestPtr l i + 137#64))
    (write : ∀ t, Kept s t → t.mem = s.mem → ENREndpoint.RISCV64.OrdinaryWrite
      (put t .nextPC (fallPC base 104)) (requestPtr l i + 137#64) (p.physical (requestPtr l i + 137#64)) 1)
    (after : Guard p base initial (incremented p base l i s)) :
    Total (Step c) (Audit c) (.body .increase) s
      (Inv p base l i d code initial (if (chosen i).seen.toNat + 1 < limit (chosen i) (reported i) then .extend else .retire)) := by
  obtain ⟨h,data,req,limitReg⟩ := w
  have prior := data.1.choose_spec.1
  have area : SendMessage.Within (Crypto.Baseline.Region.mk (requestPtr l i + 137#64) 1) l.stateArea :=
    request_cell o.before.valid prior.selected (off := 137) (width := 1) (by decide) (by decide)
  let a := (seenState base ((chosen i).seen.zeroExtend 64) s)
  let b := (countState base ((chosen i).seen.zeroExtend 64) (seenState base ((chosen i).seen.zeroExtend 64) s))
  let t := (setSeenState p base (requestPtr l i) (num ((chosen i).seen.toNat + 1)) (countState base ((chosen i).seen.zeroExtend 64) (seenState base ((chosen i).seen.zeroExtend 64) s)))
  have raw : mappedBytes (view p s) (requestPtr l i + 137#64) 1 = (chosen i).seen := data.2.1
  obtain ⟨pa,ka⟩ := seen_run guard h.pc req read (congrArg (BitVec.zeroExtend 64) raw)
  have first := travel_seen base ((chosen i).seen.zeroExtend 64) s
  have curA := first.pins h (advance_pc _ _ _ _)
  have left : a.regs.get? .x6 = some ((chosen i).seen.zeroExtend 64) := by
    unfold a seenState; exact advance_here _ _ _ _ (by decide)
  obtain ⟨pb,kb⟩ := count_run (guard.follow ka first.mem) curA.pc left
  have step := first.trans (travel_count base ((chosen i).seen.zeroExtend 64) a)
  have pin := step.pins h (advance_pc _ _ _ _)
  have loc : b.regs.get? .x9 = some (requestPtr l i) := by
    simp (disch := decide) only [b,countState,seenState,advanceData,read_put_other]
    exact req
  have val : b.regs.get? .x6 = some (num ((chosen i).seen.toNat + 1)) := by
    simp (disch := decide) only [b,countState,advanceData,read_put_other,read_put,received]
  have keep := ka.trans kb
  have pc := setSeen_run (guard.follow keep step.mem) pin.pc loc val (write _ keep step.mem)
  obtain ⟨patch,pins⟩ := edit1 o (num ((chosen i).seen.toNat + 1)) 104 area pin
  rw [show fallPC base 104 = sitePC base 105 from pc_add base 104 105 _ rfl] at pins
  have left' : t.regs.get? .x6 = some (num ((chosen i).seen.toNat + 1)) := by
    unfold t setSeenState stored8
    rw [read_put_other _ _ _ _ (by decide)]
    change (put b .nextPC (fallPC base 104)).regs.get? .x6 = _
    rw [read_put_other _ _ _ _ (by decide)]
    exact val
  have right : t.regs.get? .x5 = some (num (limit (chosen i) (reported i))) := by
    unfold t setSeenState stored8
    rw [read_put_other _ _ _ _ (by decide)]
    change (put b .nextPC (fallPC base 104)).regs.get? .x5 = _
    simp (disch := decide) only [b,countState,seenState,advanceData,read_put_other]
    exact limitReg
  have request : t.regs.get? .x9 = some (record l (indexOf i)).base := by
    unfold t setSeenState stored8
    rw [read_put_other _ _ _ _ (by decide)]
    change (put b .nextPC (fallPC base 104)).regs.get? .x9 = _
    rw [read_put_other _ _ _ _ (by decide)]
    exact loc
  obtain ⟨pd,_⟩ := needMore_run after pins.pc left' right
  have final := (travel_needMore base (num ((chosen i).seen.toNat + 1)) (num (limit (chosen i) (reported i))) t).pins pins (branch_pc _ _)
  have done := data.increased (record_views p t) patch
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
    exact ⟨final,done,by rw [needMoreState,branch_other _ _ _ (by decide) (by decide)]; exact request,if_pos more⟩
  · rename_i full
    rw [if_neg full] at final
    exact ⟨final,done,by rw [needMoreState,branch_other _ _ _ (by decide) (by decide)]; exact request,if_neg full⟩

end Discv5.OnNodes.RISCV64
