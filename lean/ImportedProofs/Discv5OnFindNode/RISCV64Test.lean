import ImportedProofs.Discv5OnFindNode.RISCV64Move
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

theorem absent_rule (_o : Start p base l i d code initial)
    (empty : i.query.children[1]? = none)
    (w : Inv p base l i d code initial .present s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .present) s (Inv p base l i d code initial .leave) := by
  obtain ⟨h,kept,value⟩ := w
  obtain ⟨path,_⟩ := msg_fieldResult_run guard h.pc value
  have step := travel_msg_fieldResult base (field l i.query) s
  have pins := step.pins h (branch_pc _ _)
  have zero := field_missing l empty
  have pick : msg_fieldResultTarget (field l i.query) = 121 := by rw [zero]; rfl
  have reject := no_list i (by rw [operands,empty])
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact ⟨pins,rejected reject (by rw [(step.data p)]; exact kept)⟩

theorem present_rule (o : Start p base l i d code initial)
    (hit : i.query.children[1]? = some z)
    (w : Inv p base l i d code initial .present s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .present) s (Inv p base l i d code initial .kind) := by
  obtain ⟨h,kept,value⟩ := w
  obtain ⟨path,_⟩ := msg_fieldResult_run guard h.pc value
  have step := travel_msg_fieldResult base (field l i.query) s
  have pins := step.pins h (branch_pc _ _)
  have nonzero := o.before.decoded.field_nonzero o.before.valid hit
  have pick : msg_fieldResultTarget (field l i.query) = 18 := by
    simp [msg_fieldResultTarget]
    exact nonzero
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact ⟨pins,by rw [(step.data p)]; exact kept,(by simp (disch := decide) only [msg_fieldResultState,branch_other]; exact value),nonzero⟩

theorem invalid_rule (_o : Start p base l i d code initial)
    (bad : scalar z = none) (reject : selected i = none)
    (w : Inv p base l i d code initial (.decode j ds z) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .decode) s (Inv p base l i d code initial .leave) := by
  obtain ⟨h,status,_⟩ := w
  rw [bad] at status
  change s.regs.get? .x11 = some (0#64) at status
  obtain ⟨path,_⟩ := item_uintResult_run guard h.toPinned.pc status
  have step := travel_item_uintResult base 0#64 s
  have pins := step.pins h.toPinned (branch_pc _ _)
  apply local_step path (by intro a; cases a)
  exact ⟨pins,rejected reject (by rw [(step.data p)]; exact h.kept)⟩

theorem valid_rule (_o : Start p base l i d code initial)
    (ok : scalar z = some v)
    (w : Inv p base l i d code initial (.decode j ds z) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .decode) s (Inv p base l i d code initial (.range j ds v)) := by
  obtain ⟨h,status,word⟩ := w
  rw [ok] at status
  change s.regs.get? .x11 = some (1#64) at status
  obtain ⟨path,_⟩ := item_uintResult_run guard h.toPinned.pc status
  have step := travel_item_uintResult base 1#64 s
  have pins := step.pins h.toPinned (branch_pc _ _)
  apply local_step path (by intro a; cases a)
  exact ⟨h.move pins (step.data p) (by simp (disch := decide) only [item_uintResultState,branch_other]; exact h.ix) (by simp (disch := decide) only [item_uintResultState,branch_other]) (by simp (disch := decide) only [item_uintResultState,branch_other]) (by simp (disch := decide) only [item_uintResultState,branch_other]),
    (by simp (disch := decide) only [item_uintResultState,branch_other]; exact word v ok)⟩

end Discv5.OnFindNode.RISCV64
