import ImportedProofs.Discv5OnFindNode.X86_64Store
namespace Discv5.OnFindNode.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}
variable {auth : MsgFinish.X86_64.Authority}

variable {c : Driver l i d code initial}

theorem insert_rule (o : Start l i d code initial)
    (ok : Valid (ds ++ [v.toNat]))
    (w : Inv l i d code initial (.insert j ds v) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body (.insert ds.length)) s (Inv l i d code initial (.inspect j (ds ++ [v.toNat]))) := by
  have h : Probing l i d code initial (sitePC initial.rip 44) j ds v ds.length s := w
  have room := h.room
  have area := distance_in o.before.valid room
  have loc : s.regs.r15 + 13280#64 + (s.regs.r12 <<< 3) = (distances l ds.length) := by
    rw [h.work,h.nDist]
    rfl
  obtain ⟨writePath,curB⟩ := putDistance_run o.entry (h.toPinned.cursor o guard) loc h.value
    (writable_text o area)
  obtain ⟨patch,stored⟩ := edit o v (sitePC initial.rip 45) area h.toPinned
  obtain ⟨pathC,curC⟩ := addedDistance_run o.entry curB (o.valid _)
  have stepC := travel_addedDistance initial.rip (putWord s (sitePC initial.rip 45) (distances l ds.length) v)
  have pinsC := stepC.pins stored curC.pc
  have source : Patch l code (distances l ds.length) v (byteView s.mem) (byteView (addedDistanceState initial.rip  (putWord s (sitePC initial.rip 45) (distances l ds.length) v)).mem) := by
    rw [stepC.data]
    exact patch
  have count' : (addedDistanceState initial.rip  (putWord s (sitePC initial.rip 45) (distances l ds.length) v)).regs.r12 = num (ds.length+1) := by
    change s.regs.r12 + 1 = _
    rw [h.nDist,num_inc]
  apply local_step (writePath.append pathC) (by intro a; cases a)
  obtain ⟨cells,keep⟩ := source.distance o.envelope o.before.valid room h.cells
  refine ⟨pinsC,h.kept.trans keep,ok,cells,h.ix,h.limitReg,
    h.baseReg,?_⟩
  simpa only [List.length_append,List.length_cons,List.length_nil] using count'

end Discv5.OnFindNode.X86_64
