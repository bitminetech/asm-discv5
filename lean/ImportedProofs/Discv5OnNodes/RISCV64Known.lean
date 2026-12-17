import ImportedProofs.Discv5OnNodes.Tally
import ImportedProofs.Discv5OnNodes.RISCV64FrameE
import ImportedProofs.Discv5OnNodes.RISCV64Visit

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

theorem known_rule (_o : Start p base l i d code initial)
    (test : (chosen i).total = 0)
    (w : Inv p base l i d code initial .known s) (guard : Guard p base initial s)
    (read : ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (requestPtr l i + 138#64)) :
    Total (Step c) (Audit c) (.body .known) s (Inv p base l i d code initial .setLimit) := by
  obtain ⟨h,scan,req,count⟩ := w
  have raw : mappedBytes (view p s) (requestPtr l i + 138#64) 1 = (chosen i).total :=
    scan.details.total
  obtain ⟨pathA,kept⟩ := oldTotal_run guard h.pc req read
    (congrArg (BitVec.zeroExtend 64) raw)
  have prev := travel_oldTotal base ((chosen i).total.zeroExtend 64) s
  have guardA := Guard.follow guard kept prev.mem
  have cursor := prev.pins h (advance_pc _ _ _ _)
  have value : (oldTotalState base ((chosen i).total.zeroExtend 64) s).regs.get? .x5 = some ((chosen i).total.zeroExtend 64) := by
    unfold oldTotalState
    exact advance_here _ _ _ _ (by decide)
  obtain ⟨pathB,_⟩ := knownTotal_run guardA cursor.pc value
  have step := prev.trans (travel_knownTotal base ((chosen i).total.zeroExtend 64) (oldTotalState base ((chosen i).total.zeroExtend 64) s))
  have pins := step.pins h (branch_pc _ _)
  have pick : knownTotalTarget ((chosen i).total.zeroExtend 64) = 96 := by
    rw [test]; rfl
  rw [pick] at pins
  apply local_step (pathA.append pathB) (by intro e; cases e)
  exact ⟨pins,scan,by simp (disch := decide) only [knownTotalState,branchState,oldTotalState,advanceData,read_put_other]; exact req,
    by simp (disch := decide) only [knownTotalState,branchState,oldTotalState,advanceData,read_put_other]; exact count,test⟩

theorem hasTotal_rule (_o : Start p base l i d code initial)
    (test : ¬ ((chosen i).total = 0))
    (w : Inv p base l i d code initial .known s) (guard : Guard p base initial s)
    (read : ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (requestPtr l i + 138#64)) :
    Total (Step c) (Audit c) (.body .known) s (Inv p base l i d code initial .increase) := by
  obtain ⟨h,scan,req,count⟩ := w
  have raw : mappedBytes (view p s) (requestPtr l i + 138#64) 1 = (chosen i).total :=
    scan.details.total
  obtain ⟨pathA,kept⟩ := oldTotal_run guard h.pc req read
    (congrArg (BitVec.zeroExtend 64) raw)
  have prev := travel_oldTotal base ((chosen i).total.zeroExtend 64) s
  have guardA := Guard.follow guard kept prev.mem
  have cursor := prev.pins h (advance_pc _ _ _ _)
  have value : (oldTotalState base ((chosen i).total.zeroExtend 64) s).regs.get? .x5 = some ((chosen i).total.zeroExtend 64) := by
    unfold oldTotalState
    exact advance_here _ _ _ _ (by decide)
  obtain ⟨pathB,_⟩ := knownTotal_run guardA cursor.pc value
  have step := prev.trans (travel_knownTotal base ((chosen i).total.zeroExtend 64) (oldTotalState base ((chosen i).total.zeroExtend 64) s))
  have pins := step.pins h (branch_pc _ _)
  have pick : knownTotalTarget ((chosen i).total.zeroExtend 64) = 102 := by
    have nz : (chosen i).total.zeroExtend 64 ≠ 0#64 := by
      intro bad
      apply test
      apply BitVec.eq_of_toNat_eq
      have fit := (chosen i).total.isLt
      have eq := congrArg BitVec.toNat bad
      rw [widen,num_nat (by omega)] at eq
      exact eq
    simp [knownTotalTarget,nz]
  rw [pick] at pins
  apply local_step (pathA.append pathB) (by intro e; cases e)
  exact ⟨pins,scan.known test,by simp (disch := decide) only [knownTotalState,branchState,oldTotalState,advanceData,read_put_other]; exact req,
    by simp (disch := decide) only [knownTotalState,branchState,oldTotalState,advanceData,read_put_other,read_put]; exact congrArg some (saved_limit test _)⟩

end Discv5.OnNodes.RISCV64
