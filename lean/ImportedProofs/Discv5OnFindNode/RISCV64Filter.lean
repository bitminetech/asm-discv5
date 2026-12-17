import ImportedProofs.Discv5OnFindNode.RISCV64Follow
noncomputable section

namespace Discv5.OnFindNode.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}

variable {c : Driver p base l i d code initial}

theorem high_rule (_o : Start p base l i d code initial)
    (large : 256 < v.toNat)
    (w : Inv p base l i d code initial (.range j ds v) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .range) s (Inv p base l i d code initial (.inspect j ds)) := by
  obtain ⟨h,value⟩ := w
  obtain ⟨pathA,keptA⟩ := takeValue_run guard h.toPinned.pc value
  have stepA := travel_takeValue base v s
  have pinsA := stepA.pins h.toPinned (advance_pc _ _ _ _)
  have guardA := Guard.follow guard keptA stepA.mem
  have before := h.move pinsA (stepA.data p) (by simp (disch := decide) only [takeValueState,advance_other]; exact h.ix) (by simp (disch := decide) only [takeValueState,advance_other]) (by simp (disch := decide) only [takeValueState,advance_other]) (by simp (disch := decide) only [takeValueState,advance_other])
  have raw : (takeValueState base v s).regs.get? .x22 = some (v) := by unfold takeValueState; exact advance_here _ _ _ _ (by decide)
  obtain ⟨path,_⟩ := tooFar_run guardA before.toPinned.pc raw
  have step := travel_tooFar base v (takeValueState base v s)
  have pins := step.pins before.toPinned (branch_pc _ _)
  have pick : tooFarNext v = 33 := by
    simp [tooFarNext,large]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro a; cases a)
  exact before.move pins (step.data p) (by simp (disch := decide) only [tooFarState,branch_other,advance_other]; exact before.ix) (by simp (disch := decide) only [tooFarState,branch_other,advance_other]) (by simp (disch := decide) only [tooFarState,branch_other,advance_other]) (by simp (disch := decide) only [tooFarState,branch_other,advance_other])

theorem low_rule (_o : Start p base l i d code initial)
    (small : v.toNat ≤ 256)
    (w : Inv p base l i d code initial (.range j ds v) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .range) s (Inv p base l i d code initial (.capacity j ds v)) := by
  obtain ⟨h,value⟩ := w
  obtain ⟨pathA,keptA⟩ := takeValue_run guard h.toPinned.pc value
  have stepA := travel_takeValue base v s
  have pinsA := stepA.pins h.toPinned (advance_pc _ _ _ _)
  have guardA := Guard.follow guard keptA stepA.mem
  have before := h.move pinsA (stepA.data p) (by simp (disch := decide) only [takeValueState,advance_other]; exact h.ix) (by simp (disch := decide) only [takeValueState,advance_other]) (by simp (disch := decide) only [takeValueState,advance_other]) (by simp (disch := decide) only [takeValueState,advance_other])
  have raw : (takeValueState base v s).regs.get? .x22 = some (v) := by unfold takeValueState; exact advance_here _ _ _ _ (by decide)
  obtain ⟨path,_⟩ := tooFar_run guardA before.toPinned.pc raw
  have step := travel_tooFar base v (takeValueState base v s)
  have pins := step.pins before.toPinned (branch_pc _ _)
  have pick : tooFarNext v = 44 := by
    simp [tooFarNext,Nat.not_lt.mpr small]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro a; cases a)
  exact ⟨before.move pins (step.data p) (by simp (disch := decide) only [tooFarState,branch_other,advance_other]; exact before.ix) (by simp (disch := decide) only [tooFarState,branch_other,advance_other]) (by simp (disch := decide) only [tooFarState,branch_other,advance_other]) (by simp (disch := decide) only [tooFarState,branch_other,advance_other]),(by simp (disch := decide) only [tooFarState,branch_other,advance_other]; exact raw)⟩

theorem full_rule (_o : Start p base l i d code initial)
    (filled : ds.length = 16)
    (w : Inv p base l i d code initial (.capacity j ds v) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body (.capacity ds.length)) s (Inv p base l i d code initial (.inspect j ds)) := by
  obtain ⟨h,_⟩ := w
  obtain ⟨pathA,_⟩ := distanceRoom_run guard h.toPinned.pc h.nDist
  have stepA := travel_distanceRoom base (num ds.length) s
  have pinsA := stepA.pins h.toPinned (branch_pc _ _)
  have pick : distanceRoomNext (num ds.length) = 33 := by
    rw [filled]; rfl
  rw [pick] at pinsA
  have before := h.move pinsA (stepA.data p) (by simp (disch := decide) only [distanceRoomState,branch_other,advance_other]; exact h.ix) (by simp (disch := decide) only [distanceRoomState,branch_other,advance_other]) (by simp (disch := decide) only [distanceRoomState,branch_other,advance_other]) (by simp (disch := decide) only [distanceRoomState,branch_other,advance_other])
  refine local_step ?_ (by intro a; cases a) before
  rw [localTrace,if_pos filled]
  exact pathA

theorem space_rule (_o : Start p base l i d code initial)
    (room : ds.length < 16)
    (w : Inv p base l i d code initial (.capacity j ds v) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body (.capacity ds.length)) s (Inv p base l i d code initial (.probe j ds v 0)) := by
  obtain ⟨h,value⟩ := w
  obtain ⟨pathA,keptA⟩ := distanceRoom_run guard h.toPinned.pc h.nDist
  have stepA := travel_distanceRoom base (num ds.length) s
  have pinsA := stepA.pins h.toPinned (branch_pc _ _)
  have guardA := Guard.follow guard keptA stepA.mem
  have pick : distanceRoomNext (num ds.length) = 46 := by
    simp [distanceRoomNext,num_nat (by omega : ds.length ≤ 1280),room]
  rw [pick] at pinsA
  have before := h.move pinsA (stepA.data p) (by simp (disch := decide) only [distanceRoomState,branch_other,advance_other]; exact h.ix) (by simp (disch := decide) only [distanceRoomState,branch_other,advance_other]) (by simp (disch := decide) only [distanceRoomState,branch_other,advance_other]) (by simp (disch := decide) only [distanceRoomState,branch_other,advance_other])
  obtain ⟨path,_⟩ := beginUnique_run guardA before.toPinned.pc before.work
  have step := travel_beginUnique base l.scratch.base (distanceRoomState base (num ds.length) s)
  have pins := step.pins before.toPinned (advance_pc _ _ _ _)
  have raw : (distanceRoomState base (num ds.length) s).regs.get? .x22 = some (v) := (by simp (disch := decide) only [distanceRoomState,branch_other,advance_other]; exact value)
  refine local_step (t := (beginUniqueState base l.scratch.base (distanceRoomState base (num ds.length) s))) ?_ (by intro a; cases a) ?_
  · rw [localTrace,if_neg (Nat.ne_of_lt room)]
    exact pathA.append path
  · exact ⟨before.move pins (step.data p) (by simp (disch := decide) only [beginUniqueState,advance_other]; exact before.ix) (by simp (disch := decide) only [beginUniqueState,advance_other]) (by simp (disch := decide) only [beginUniqueState,advance_other]) (by simp (disch := decide) only [beginUniqueState,advance_other]),(by simp (disch := decide) only [beginUniqueState,advance_other]; exact raw),
      by unfold beginUniqueState; exact advance_here _ _ _ _ (by decide),
      by simp (disch := decide) only [beginUniqueState,advance_other,advance_here]; rfl,room⟩

theorem advance_rule (_o : Start p base l i d code initial)
    (_lt : n < ds.length)
    (w : Inv p base l i d code initial (.advance j ds v n) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .advance) s (Inv p base l i d code initial (.probe j ds v (n+1))) := by
  have h : Probing p base l i d code initial (sitePC base 55) j ds v n s := w
  obtain ⟨path,_⟩ := skipPrior_run guard h.toPinned.pc h.idx
  have step := travel_skipPrior base (num n) s
  have pins := step.pins h.toPinned (branch_pc _ _)
  apply local_step path (by intro a; cases a)
  refine ⟨h.toParsing.move pins (step.data p) (by simp (disch := decide) only [skipPriorState,branch_other,advance_other]; exact h.ix) (by simp (disch := decide) only [skipPriorState,branch_other,advance_other]) (by simp (disch := decide) only [skipPriorState,branch_other,advance_other]) (by simp (disch := decide) only [skipPriorState,branch_other,advance_other]),(by simp (disch := decide) only [skipPriorState,branch_other,advance_other]; exact h.value),?_,(by simp (disch := decide) only [skipPriorState,branch_other,advance_other]; exact h.arr),h.room⟩
  simp (disch := decide) only [skipPriorState,branch_other,advance_here,num_inc]

end Discv5.OnFindNode.RISCV64
