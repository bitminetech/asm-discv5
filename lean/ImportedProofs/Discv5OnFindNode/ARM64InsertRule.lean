import ImportedProofs.Discv5OnFindNode.ARM64Store
namespace Discv5.OnFindNode.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}

variable {c : Driver l i d code initial}

theorem insert_rule (o : Start l i d code initial)
    (ok : Valid (ds ++ [v.toNat]))
    (w : Inv l i d code initial (.insert j ds v) s) (guard : Guard initial s)
    (write : s.mem.canWrite (distances l ds.length) 8 = true) :
    Total (Step c) (Audit c) (.body (.insert ds.length)) s (Inv l i d code initial (.inspect j (ds ++ [v.toNat]))) := by
  have h : Probing l i d code initial (sitePC initial.pc 48) j ds v ds.length s := w
  have room := h.room
  have area := distance_in o.before.valid room
  have loc : s.readReg64 (.gpr 10) + (s.readReg64 (.gpr 22) <<< 3) = (distances l ds.length) := by
    rw [h.arr,h.nDist]
    rfl
  obtain ⟨writePath,curB⟩ := putDistance_run o.entry (h.toPinned.cursor o guard) loc h.value
    (show s.mem.canWrite (distances l ds.length) 8 = true from write) (writable_text o area)
  obtain ⟨patch,stored⟩ := edit o v (sitePC initial.pc 49) area h.toPinned
  obtain ⟨pathC,curC⟩ := addedDistance_run o.entry curB
  have stepC := travel_addedDistance initial.pc (putWord s (sitePC initial.pc 49) (distances l ds.length) v)
  have pinsC := stepC.pins stored curC.pc
  have source : Patch l code (distances l ds.length) v s.mem (addedDistanceState initial.pc  (putWord s (sitePC initial.pc 49) (distances l ds.length) v)).mem := by
    rw [stepC.data]
    exact patch
  have count' : (addedDistanceState initial.pc  (putWord s (sitePC initial.pc 49) (distances l ds.length) v)).readReg64 (.gpr 22) = num (ds.length+1) := by
    change s.readReg64 (.gpr 22) + 1 = _
    rw [h.nDist,num_inc]
  apply local_step (writePath.append pathC) (by intro a; cases a)
  obtain ⟨cells,keep⟩ := source.distance o.envelope o.before.valid room h.cells
  refine ⟨pinsC,h.kept.trans keep,ok,cells,h.ix,h.limitReg,
    h.baseReg,?_⟩
  simpa only [List.length_append,List.length_cons,List.length_nil] using count'

end Discv5.OnFindNode.ARM64
