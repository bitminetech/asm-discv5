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

theorem insert_rule (o : Start p base l i d code initial)
    (ok : Valid (ds ++ [v.toNat]))
    (w : Inv p base l i d code initial (.insert j ds v) s) (guard : Guard p base initial s)
    (write : Discv5.Bucket.RISCV64.OrdinaryWordWrite
      (put (appendAddressState base (num ds.length) (l.scratch.base+13280#64) s) .nextPC (fallPC base 59)) (distances l ds.length) (p.physical (distances l ds.length)))
    (map : Contiguous p (distances l ds.length))
    (next : Guard p base initial (storedWord p base 59 (appendAddressState base (num ds.length) (l.scratch.base+13280#64) s) (distances l ds.length) v)) :
    Total (Step c) (Audit c) (.body (.insert ds.length)) s (Inv p base l i d code initial (.inspect j (ds ++ [v.toNat]))) := by
  have h : Probing p base l i d code initial (sitePC base 57) j ds v ds.length s := w
  have room := h.room
  have area := distance_in o.before.valid room
  obtain ⟨pathA,keptA⟩ := appendAddress_run guard h.toPinned.pc h.nDist h.arr
  have stepA := travel_appendAddress base (num ds.length) (l.scratch.base+13280#64) s
  have pinsA := stepA.pins h.toPinned (advance_pc _ _ _ _)
  have guardA := Guard.follow guard keptA stepA.mem
  have loc : ((appendAddressState base (num ds.length) (l.scratch.base+13280#64) s).regs.get? .x28) = some (distances l ds.length) := by
    simp (disch := decide) only [appendAddressState,advance_here]
    rw [BitVec.add_comm]
    rfl
  have value : (appendAddressState base (num ds.length) (l.scratch.base+13280#64) s).regs.get? .x22 = some (v) := (by simp (disch := decide) only [appendAddressState,advance_other]; exact h.value)
  have write' : Discv5.Bucket.RISCV64.OrdinaryWordWrite
      (put (appendAddressState base (num ds.length) (l.scratch.base+13280#64) s) .nextPC (fallPC base 59)) ((distances l ds.length)+0#64) (p.physical ((distances l ds.length)+0#64)) := by
    rw [BitVec.add_zero]; exact write
  have aligned : ((distances l ds.length)+0#64).toNat % 8 = 0 := by
    rw [BitVec.add_zero]; exact distance_aligned o room
  have writePath := putDistance_run guardA pinsA.pc loc value write' aligned
  unfold putDistanceState at writePath
  rw [BitVec.add_zero] at writePath
  obtain ⟨patch,stored⟩ := edit o v 59 area map pinsA
  have count : (storedWord p base 59 (appendAddressState base (num ds.length) (l.scratch.base+13280#64) s) (distances l ds.length) v).regs.get? .x20 = some (num ds.length) := by
    simp (disch := decide) only [stored_other,appendAddressState,advance_other]
    exact h.nDist
  have atNext : fallPC base 59 = sitePC base 60 := pc_add _ _ _ _ rfl
  rw [atNext] at stored
  obtain ⟨pathC,_⟩ := addedDistance_run next stored.pc count
  have stepC := travel_addedDistance base (num ds.length) (storedWord p base 59 (appendAddressState base (num ds.length) (l.scratch.base+13280#64) s) (distances l ds.length) v)
  have pinsC := stepC.pins stored (branch_pc _ _)
  have source : Patch l code (distances l ds.length) v (ramView p s) (ramView p (addedDistanceState base (num ds.length) (storedWord p base 59 (appendAddressState base (num ds.length) (l.scratch.base+13280#64) s) (distances l ds.length) v))) := by
    rw [stepC.data p]
    rw [(stepA.data p)] at patch
    exact patch
  have count' : (addedDistanceState base (num ds.length) (storedWord p base 59 (appendAddressState base (num ds.length) (l.scratch.base+13280#64) s) (distances l ds.length) v)).regs.get? .x20 = some (num (ds.length+1)) := by
    simp (disch := decide) only [addedDistanceState,branch_other,advance_here,num_inc]
  apply local_step ((pathA.append writePath).append pathC) (by intro a; cases a)
  obtain ⟨cells,keep⟩ := source.distance o.envelope o.before.valid room h.cells
  refine ⟨pinsC,h.kept.trans keep,ok,cells,(by simp (disch := decide) only [addedDistanceState,branch_other,advance_other,stored_other,appendAddressState]; exact h.ix),(by simp (disch := decide) only [addedDistanceState,branch_other,advance_other,stored_other,appendAddressState]; exact h.limitReg),
    (by simp (disch := decide) only [addedDistanceState,branch_other,advance_other,stored_other,appendAddressState]; exact h.baseReg),?_⟩
  simpa only [List.length_append,List.length_cons,List.length_nil] using count'

end Discv5.OnFindNode.RISCV64
