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

theorem self_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial (.self ds n ys) s) (guard : Guard p base initial s)
    (write : Discv5.Bucket.RISCV64.OrdinaryWordWrite
      (put (selfAddressState base l.scratch.base (num ys.length) s) .nextPC (fallPC base 80)) (selectorAt l ys.length) (p.physical (selectorAt l ys.length)))
    (map : Contiguous p (selectorAt l ys.length))
    (next : Guard p base initial (storedWord p base 80 (selfAddressState base l.scratch.base (num ys.length) s) (selectorAt l ys.length) 0#64)) :
    Total (Step c) (Audit c) (.body (.self ys.length)) s (Inv p base l i d code initial (.results ds n (ys ++ [.localRecord]))) := by
  obtain ⟨h,room⟩ := w
  have area := selector_in o.before.valid room
  obtain ⟨pathA,keptA⟩ := selfAddress_run guard h.toPinned.pc h.work h.outCount
  have stepA := travel_selfAddress base l.scratch.base (num ys.length) s
  have pinsA := stepA.pins h.toPinned (advance_pc _ _ _ _)
  have guardA := Guard.follow guard keptA stepA.mem
  have loc : ((selfAddressState base l.scratch.base (num ys.length) s).regs.get? .x5) = some (selectorAt l ys.length) := by
    simp (disch := decide) only [selfAddressState,advance_here]
    rfl
  have write' : Discv5.Bucket.RISCV64.OrdinaryWordWrite
      (put (selfAddressState base l.scratch.base (num ys.length) s) .nextPC (fallPC base 80)) ((selectorAt l ys.length)+0#64) (p.physical ((selectorAt l ys.length)+0#64)) := by
    rw [BitVec.add_zero]; exact write
  have aligned : ((selectorAt l ys.length)+0#64).toNat % 8 = 0 := by
    rw [BitVec.add_zero]; exact choice_aligned o room
  have writePath := putSelf_run guardA pinsA.pc loc write' aligned
  unfold putSelfState at writePath
  rw [BitVec.add_zero] at writePath
  obtain ⟨patch,stored⟩ := edit o 0#64 80 area map pinsA
  have count : (storedWord p base 80 (selfAddressState base l.scratch.base (num ys.length) s) (selectorAt l ys.length) 0#64).regs.get? .x21 = some (num ys.length) := by
    simp (disch := decide) only [stored_other,selfAddressState,advance_other]
    exact h.outCount
  have atNext : fallPC base 80 = sitePC base 81 := pc_add _ _ _ _ rfl
  rw [atNext] at stored
  obtain ⟨pathC,_⟩ := addedSelf_run next stored.pc count
  have stepC := travel_addedSelf base (num ys.length) (storedWord p base 80 (selfAddressState base l.scratch.base (num ys.length) s) (selectorAt l ys.length) 0#64)
  have pinsC := stepC.pins stored (branch_pc _ _)
  have source : Patch l code (selectorAt l ys.length) 0#64 (ramView p s) (ramView p (addedSelfState base (num ys.length) (storedWord p base 80 (selfAddressState base l.scratch.base (num ys.length) s) (selectorAt l ys.length) 0#64))) := by
    rw [stepC.data p]
    rw [(stepA.data p)] at patch
    exact patch
  have count' : (addedSelfState base (num ys.length) (storedWord p base 80 (selfAddressState base l.scratch.base (num ys.length) s) (selectorAt l ys.length) 0#64)).regs.get? .x21 = some (num (ys.length+1)) := by
    simp (disch := decide) only [addedSelfState,branch_other,advance_here,num_inc]
  apply local_step ((pathA.append writePath).append pathC) (by intro a; cases a)
  obtain ⟨cells,picks,keep⟩ := Patch.choice o.envelope o.before.valid h.valid.size room h.cells h.picks
    .localRecord source
  refine ⟨pinsC,h.kept.trans keep,h.valid,cells,picks,by simp; omega,
    (by simp (disch := decide) only [addedSelfState,branch_other,advance_other,stored_other,selfAddressState]; exact h.nDist),?_,(by simp (disch := decide) only [addedSelfState,branch_other,advance_other,stored_other,selfAddressState]; exact h.baseReg)⟩
  simpa only [List.length_append,List.length_cons,List.length_nil] using count'

end Discv5.OnFindNode.RISCV64
