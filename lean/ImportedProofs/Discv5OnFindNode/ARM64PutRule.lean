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

theorem put_rule (o : Start l i d code initial)
    (w : Inv l i d code initial (.put ds n ys dist j) s) (guard : Guard initial s)
    (write : s.mem.canWrite (selectorAt l ys.length) 8 = true) :
    Total (Step c) (Audit c) (.body (.put ys.length)) s (Inv l i d code initial (.step ds n (ys ++ [.member j]) dist j)) := by
  obtain ⟨h,room⟩ := w
  have area := selector_in o.before.valid room
  obtain ⟨pathA,curA⟩ := memberAddress_run o.entry (h.toPinned.cursor o guard)
  have stepA := travel_memberAddress initial.pc s
  have pinsA := stepA.pins h.toPinned curA.pc
  have loc : (memberAddressState initial.pc s).readReg64 (.gpr 9) + ((memberAddressState initial.pc s).readReg64 (.gpr 23) <<< 3) = (selectorAt l ys.length) := by
    change s.readReg64 (.gpr 28) + 13408#64 + (s.readReg64 (.gpr 23) <<< 3) = _
    rw [h.work,h.outCount]
    rfl
  obtain ⟨writePath,curB⟩ := putMember_run o.entry curA loc h.peer
    (show (memberAddressState initial.pc s).mem.canWrite (selectorAt l ys.length) 8 = true from write) (writable_text o area)
  obtain ⟨patch,stored⟩ := edit o (memberAt l j) (sitePC initial.pc 86) area pinsA
  obtain ⟨pathC,curC⟩ := addedMember_run o.entry curB
  have stepC := travel_addedMember initial.pc (putWord (memberAddressState initial.pc s) (sitePC initial.pc 86) (selectorAt l ys.length) (memberAt l j))
  have pinsC := stepC.pins stored curC.pc
  have source : Patch l code (selectorAt l ys.length) (memberAt l j) s.mem (addedMemberState initial.pc  (putWord (memberAddressState initial.pc s) (sitePC initial.pc 86) (selectorAt l ys.length) (memberAt l j))).mem := by
    rw [stepC.data]
    rw [(stepA.data)] at patch
    exact patch
  have count' : (addedMemberState initial.pc  (putWord (memberAddressState initial.pc s) (sitePC initial.pc 86) (selectorAt l ys.length) (memberAt l j))).readReg64 (.gpr 23) = num (ys.length+1) := by
    change s.readReg64 (.gpr 23) + 1 = _
    rw [h.outCount,num_inc]
  apply local_step ((pathA.append writePath).append pathC) (by intro a; cases a)
  obtain ⟨cells,picks,keep⟩ := Patch.choice o.envelope o.before.valid h.valid.size room h.cells h.picks
    (.member j) source
  refine ⟨⟨pinsC,h.kept.trans keep,h.valid,cells,picks,by simp; omega,
    h.nDist,?_,h.baseReg⟩,
    h.value,h.small,h.fit,h.peer,h.remaining⟩
  simpa only [List.length_append,List.length_cons,List.length_nil] using count'

end Discv5.OnFindNode.ARM64
