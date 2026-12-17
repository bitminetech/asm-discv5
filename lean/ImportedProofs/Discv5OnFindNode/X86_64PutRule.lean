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

theorem put_rule (o : Start l i d code initial)
    (w : Inv l i d code initial (.put ds n ys dist j) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body (.put ys.length)) s (Inv l i d code initial (.step ds n (ys ++ [.member j]) dist j)) := by
  obtain ⟨h,room⟩ := w
  have area := selector_in o.before.valid room
  have loc : s.regs.r15 + 13408#64 + (s.regs.r13 <<< 3) = (selectorAt l ys.length) := by
    rw [h.work,h.outCount]
    rfl
  obtain ⟨writePath,curB⟩ := putMember_run o.entry (h.toPinned.cursor o guard) loc h.peer
    (writable_text o area)
  obtain ⟨patch,stored⟩ := edit o (memberAt l j) (sitePC initial.rip 77) area h.toPinned
  obtain ⟨pathC,curC⟩ := addedMember_run o.entry curB
  have stepC := travel_addedMember initial.rip (putWord s (sitePC initial.rip 77) (selectorAt l ys.length) (memberAt l j))
  have pinsC := stepC.pins stored curC.pc
  have source : Patch l code (selectorAt l ys.length) (memberAt l j) (byteView s.mem) (byteView (addedMemberState initial.rip  (putWord s (sitePC initial.rip 77) (selectorAt l ys.length) (memberAt l j))).mem) := by
    rw [stepC.data]
    exact patch
  have count' : (addedMemberState initial.rip  (putWord s (sitePC initial.rip 77) (selectorAt l ys.length) (memberAt l j))).regs.r13 = num (ys.length+1) := by
    change s.regs.r13 + 1 = _
    rw [h.outCount,num_inc]
  apply local_step (writePath.append pathC) (by intro a; cases a)
  obtain ⟨cells,picks,keep⟩ := Patch.choice o.envelope o.before.valid h.valid.size room h.cells h.picks
    (.member j) source
  have retained := source.hold o.envelope o.before.valid area
  have saved := kept_distance (s := s) (t := (addedMemberState initial.rip  (putWord s (sitePC initial.rip 77) (selectorAt l ys.length) (memberAt l j)))) o retained
  refine ⟨⟨pinsC,h.kept.trans keep,h.valid,cells,picks,by simp; omega,
    h.nDist,?_,h.baseReg⟩,
    saved.trans h.value,h.small,h.fit,h.peer,h.remaining⟩
  simpa only [List.length_append,List.length_cons,List.length_nil] using count'

end Discv5.OnFindNode.X86_64
