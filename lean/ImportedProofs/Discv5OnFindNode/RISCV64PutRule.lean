import ImportedProofs.Discv5OnFindNode.RISCV64Store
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

theorem put_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial (.put ds n ys dist j) s) (guard : Guard p base initial s)
    (write : Discv5.Bucket.RISCV64.OrdinaryWordWrite
      (put (memberAddressState base l.scratch.base (num ys.length) s) .nextPC (fallPC base 105)) (selectorAt l ys.length) (p.physical (selectorAt l ys.length)))
    (map : Contiguous p (selectorAt l ys.length))
    (next : Guard p base initial (storedWord p base 105 (memberAddressState base l.scratch.base (num ys.length) s) (selectorAt l ys.length) (memberAt l j))) :
    Total (Step c) (Audit c) (.body (.put ys.length)) s (Inv p base l i d code initial (.step ds n (ys ++ [.member j]) dist j)) := by
  obtain ⟨h,room⟩ := w
  have area := selector_in o.before.valid room
  obtain ⟨pathA,keptA⟩ := memberAddress_run guard h.toPinned.pc h.work h.outCount
  have stepA := travel_memberAddress base l.scratch.base (num ys.length) s
  have pinsA := stepA.pins h.toPinned (advance_pc _ _ _ _)
  have guardA := Guard.follow guard keptA stepA.mem
  have loc : ((memberAddressState base l.scratch.base (num ys.length) s).regs.get? .x5) = some (selectorAt l ys.length) := by
    simp (disch := decide) only [memberAddressState,advance_here]
    rfl
  have value : (memberAddressState base l.scratch.base (num ys.length) s).regs.get? .x23 = some ((memberAt l j)) := (by simp (disch := decide) only [memberAddressState,advance_other]; exact h.peer)
  have write' : Discv5.Bucket.RISCV64.OrdinaryWordWrite
      (put (memberAddressState base l.scratch.base (num ys.length) s) .nextPC (fallPC base 105)) ((selectorAt l ys.length)+0#64) (p.physical ((selectorAt l ys.length)+0#64)) := by
    rw [BitVec.add_zero]; exact write
  have aligned : ((selectorAt l ys.length)+0#64).toNat % 8 = 0 := by
    rw [BitVec.add_zero]; exact choice_aligned o room
  have writePath := putMember_run guardA pinsA.pc loc value write' aligned
  unfold putMemberState at writePath
  rw [BitVec.add_zero] at writePath
  obtain ⟨patch,stored⟩ := edit o (memberAt l j) 105 area map pinsA
  have count : (storedWord p base 105 (memberAddressState base l.scratch.base (num ys.length) s) (selectorAt l ys.length) (memberAt l j)).regs.get? .x21 = some (num ys.length) := by
    simp (disch := decide) only [stored_other,memberAddressState,advance_other]
    exact h.outCount
  have atNext : fallPC base 105 = sitePC base 106 := pc_add _ _ _ _ rfl
  rw [atNext] at stored
  obtain ⟨pathC,_⟩ := addedMember_run next stored.pc count
  have stepC := travel_addedMember base (num ys.length) (storedWord p base 105 (memberAddressState base l.scratch.base (num ys.length) s) (selectorAt l ys.length) (memberAt l j))
  have pinsC := stepC.pins stored (advance_pc _ _ _ _)
  have source : Patch l code (selectorAt l ys.length) (memberAt l j) (ramView p s) (ramView p (addedMemberState base (num ys.length) (storedWord p base 105 (memberAddressState base l.scratch.base (num ys.length) s) (selectorAt l ys.length) (memberAt l j)))) := by
    rw [stepC.data p]
    rw [(stepA.data p)] at patch
    exact patch
  have count' : (addedMemberState base (num ys.length) (storedWord p base 105 (memberAddressState base l.scratch.base (num ys.length) s) (selectorAt l ys.length) (memberAt l j))).regs.get? .x21 = some (num (ys.length+1)) := by
    simp (disch := decide) only [addedMemberState,advance_here,num_inc]
  apply local_step ((pathA.append writePath).append pathC) (by intro a; cases a)
  obtain ⟨cells,picks,keep⟩ := Patch.choice o.envelope o.before.valid h.valid.size room h.cells h.picks
    (.member j) source
  refine ⟨⟨pinsC,h.kept.trans keep,h.valid,cells,picks,by simp; omega,
    (by simp (disch := decide) only [addedMemberState,advance_other,stored_other,memberAddressState]; exact h.nDist),?_,(by simp (disch := decide) only [addedMemberState,advance_other,stored_other,memberAddressState]; exact h.baseReg)⟩,
    by unfold Wanted; simp (disch := decide) only [addedMemberState,advance_other,stored_other,memberAddressState]; exact h.value,h.small,h.fit,(by simp (disch := decide) only [addedMemberState,advance_other,stored_other,memberAddressState]; exact h.peer),(by simp (disch := decide) only [addedMemberState,advance_other,stored_other,memberAddressState]; exact h.remaining)⟩
  simpa only [List.length_append,List.length_cons,List.length_nil] using count'

end Discv5.OnFindNode.RISCV64
