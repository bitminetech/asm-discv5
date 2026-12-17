import ImportedProofs.Discv5OnFindNode.X86_64Move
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

theorem absent_rule (o : Start l i d code initial)
    (empty : i.query.children[1]? = none)
    (w : Inv l i d code initial .present s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .present) s (Inv l i d code initial .leave) := by
  obtain ⟨h,kept,value⟩ := w
  obtain ⟨path,cursor⟩ := msg_fieldResult_run o.entry (h.cursor o guard) value (o.valid _)
  have step := travel_msg_fieldResult initial.rip (field l i.query) s
  have pins := step.pins h cursor.pc
  have zero := field_missing l empty
  have pick : msg_fieldResultTarget (field l i.query) = 92 := by rw [zero]; rfl
  have reject := no_list i (by rw [operands,empty])
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact ⟨pins,rejected reject (by rw [(step.data)]; exact kept)⟩

theorem present_rule (o : Start l i d code initial)
    (hit : i.query.children[1]? = some z)
    (w : Inv l i d code initial .present s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .present) s (Inv l i d code initial .kind) := by
  obtain ⟨h,kept,value⟩ := w
  obtain ⟨path,cursor⟩ := msg_fieldResult_run o.entry (h.cursor o guard) value (o.valid _)
  have step := travel_msg_fieldResult initial.rip (field l i.query) s
  have pins := step.pins h cursor.pc
  have nonzero := o.before.decoded.field_nonzero o.before.valid hit
  have pick : msg_fieldResultTarget (field l i.query) = 12 := by
    simp [msg_fieldResultTarget]
    exact nonzero
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  exact ⟨pins,by rw [(step.data)]; exact kept,value,nonzero⟩

theorem invalid_rule (o : Start l i d code initial)
    (bad : scalar z = none) (reject : selected i = none)
    (w : Inv l i d code initial (.decode j ds z) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .decode) s (Inv l i d code initial .leave) := by
  obtain ⟨h,status,_⟩ := w
  rw [bad] at status
  change s.regs.rdx = 0#64 at status
  obtain ⟨path,cursor⟩ := item_uintResult_run o.entry (h.toPinned.cursor o guard) status (o.valid _)
  have step := travel_item_uintResult initial.rip 0#64 s
  have pins := step.pins h.toPinned cursor.pc
  apply local_step path (by intro a; cases a)
  exact ⟨pins,rejected reject (by rw [(step.data)]; exact h.kept)⟩

theorem valid_rule (o : Start l i d code initial)
    (ok : scalar z = some v)
    (w : Inv l i d code initial (.decode j ds z) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .decode) s (Inv l i d code initial (.range j ds v)) := by
  obtain ⟨h,status,word⟩ := w
  rw [ok] at status
  change s.regs.rdx = 1#64 at status
  obtain ⟨path,cursor⟩ := item_uintResult_run o.entry (h.toPinned.cursor o guard) status (o.valid _)
  have step := travel_item_uintResult initial.rip 1#64 s
  have pins := step.pins h.toPinned cursor.pc
  apply local_step path (by intro a; cases a)
  exact ⟨h.move pins (step.data) h.ix rfl rfl rfl,
    word v ok⟩

end Discv5.OnFindNode.X86_64
