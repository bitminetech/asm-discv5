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

theorem next_run (_o : Start p base l i d code initial)
    (hit : ds[n]? = some dist) (w : Inv p base l i d code initial (.next ds n ys) s) (guard : Guard p base initial s)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (distances l n)) :
    ∃ t, BodyReplay base (link initial) s (localTrace base initial l i (.next n)) t ∧
      Choosing p base l i d code initial (sitePC base (remoteNodeTarget (num dist))) ds (n+1) ys t ∧ Wanted l t dist ∧ dist ≤ 256 ∧ ys.length < 16 := by
  obtain ⟨h,room⟩ := w
  obtain ⟨lt,found⟩ := List.getElem?_eq_some_iff.mp hit
  have cell := h.cells n lt
  rw [found] at cell
  have read' : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (distances l n+0#64) := by
    rw [BitVec.add_zero]; exact read
  have word : mappedBytes (view p s) (distances l n+0#64) 8 = num dist := by
    rw [BitVec.add_zero,← view_word]
    exact cell
  obtain ⟨pathA,keptA⟩ := nextDistance_run guard h.toPinned.pc h.work h.baseReg read' word
  have stepA := travel_nextDistance base l.scratch.base (num n) (num dist) s
  have pinsA := stepA.pins h.toPinned (advance_pc _ _ _ _)
  have guardA := Guard.follow guard keptA stepA.mem
  have count : (nextDistanceState base l.scratch.base (num n) (num dist) s).regs.get? .x25 = some (num (n+1)) := by
    simp (disch := decide) only [nextDistanceState,advance_here,num_inc]
  have before := h.move pinsA (stepA.data p) count (by simp (disch := decide) only [nextDistanceState,advance_other]) (by simp (disch := decide) only [nextDistanceState,advance_other])
  have raw : (nextDistanceState base l.scratch.base (num n) (num dist) s).regs.get? .x22 = some (num dist) := by simp (disch := decide) only [nextDistanceState,advance_other,advance_here]
  obtain ⟨path,_⟩ := remoteNode_run guardA before.toPinned.pc raw
  have step := travel_remoteNode base (num dist) (nextDistanceState base l.scratch.base (num n) (num dist) s)
  have pins := step.pins before.toPinned (branch_pc _ _)
  exact ⟨_,pathA.append path,
    before.move pins (step.data p) (by simp (disch := decide) only [remoteNodeState,branch_other]; exact before.baseReg) (by simp (disch := decide) only [remoteNodeState,branch_other]) (by simp (disch := decide) only [remoteNodeState,branch_other]),
    by unfold Wanted; simp (disch := decide) only [remoteNodeState,branch_other]; exact raw,
    valid_value h.valid hit,room⟩

theorem zero_rule (o : Start p base l i d code initial)
    (zero : ds[n]? = some 0)
    (w : Inv p base l i d code initial (.next ds n ys) s) (guard : Guard p base initial s)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (distances l n)) :
    Total (Step c) (Audit c) (.body (.next n)) s (Inv p base l i d code initial (.self ds (n+1) ys)) := by
  obtain ⟨t,path,next,_,_,room⟩ := next_run o zero w guard read
  exact local_step path (by intro a; cases a) ⟨next,room⟩

theorem positive_rule (o : Start p base l i d code initial)
    (hit : ds[n]? = some dist) (pos : dist ≠ 0)
    (w : Inv p base l i d code initial (.next ds n ys) s) (guard : Guard p base initial s)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (distances l n)) :
    Total (Step c) (Audit c) (.body (.next n)) s (Inv p base l i d code initial (.remote ds (n+1) ys dist)) := by
  obtain ⟨t,path,next,wanted,small,room⟩ := next_run o hit w guard read
  have ne : num dist ≠ 0#64 := by
    intro eq
    apply pos
    have val := congrArg BitVec.toNat eq
    rw [num_nat (by omega)] at val
    exact val
  have pick : remoteNodeTarget (num dist) = 83 := by simp [remoteNodeTarget,ne]
  rw [pick] at next
  exact local_step path (by intro a; cases a) ⟨next,wanted,small,room⟩

end Discv5.OnFindNode.RISCV64
