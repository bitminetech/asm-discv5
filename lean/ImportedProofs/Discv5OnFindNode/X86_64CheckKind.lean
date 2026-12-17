import ImportedProofs.Discv5OnFindNode.X86_64Follow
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

theorem wrong_rule (o : Start l i d code initial)
    (b : ByteArray) (hit : i.query.children[1]? = some (.bytes b))
    (w : Inv l i d code initial .kind s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .kind) s (Inv l i d code initial .leave) := by
  obtain ⟨h,keep,value,_⟩ := w
  have data : (byteView s.mem).read64 (field l i.query) = 1#64 := (o.before.keep keep).decoded.kind _ hit
  have word : s.mem.readSize .q (field l i.query+0#64) = 1#64 := by
    rw [BitVec.add_zero,byteView_read64]
    exact data
  obtain ⟨path,cur⟩ := kind_run o.entry (h.cursor o guard) value word (o.valid _)
  have step := travel_kind initial.rip 1#64 s
  have pins := step.pins h cur.pc
  have pick : kindNext 1#64 = 92 := by decide
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  have preserved : Preserved l (byteView initial.mem) (byteView (kindState initial.rip 1#64 s).mem) := by
    rw [(step.data)]
    exact keep
  exact ⟨pins,rejected (no_list i (by rw [operands,hit])) preserved⟩

theorem list_rule (o : Start l i d code initial)
    (xs : List Item) (hit : i.query.children[1]? = some (.list xs))
    (w : Inv l i d code initial .kind s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .kind) s (Inv l i d code initial .parse) := by
  obtain ⟨h,keep,value,_⟩ := w
  have data : (byteView s.mem).read64 (field l i.query) = 2#64 := (o.before.keep keep).decoded.kind _ hit
  have word : s.mem.readSize .q (field l i.query+0#64) = 2#64 := by
    rw [BitVec.add_zero,byteView_read64]
    exact data
  obtain ⟨path,cur⟩ := kind_run o.entry (h.cursor o guard) value word (o.valid _)
  have step := travel_kind initial.rip 2#64 s
  have pins := step.pins h cur.pc
  have pick : kindNext 2#64 = 14 := by decide
  rw [pick] at pins
  apply local_step path (by intro a; cases a)
  have preserved : Preserved l (byteView initial.mem) (byteView (kindState initial.rip 2#64 s).mem) := by
    rw [(step.data)]
    exact keep
  exact ⟨pins,preserved,value⟩

end Discv5.OnFindNode.X86_64
