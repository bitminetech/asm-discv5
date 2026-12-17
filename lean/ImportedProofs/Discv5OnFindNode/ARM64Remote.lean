import ImportedProofs.Discv5OnFindNode.ARM64Follow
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

theorem remote_rule (o : Start l i d code initial)
    (w : Inv l i d code initial (.remote ds n ys dist) s) (guard : Guard initial s)
    (read : s.mem.canRead (l.scratch.base+8#64) 8 = true) :
    Total (Step c) (Audit c) (.body .remote) s (Inv l i d code initial (.scan ds n ys dist 0)) := by
  obtain ⟨h,wanted,small,_⟩ := w
  have word : s.mem.read64 (l.scratch.base+8#64) = l.state := by
    exact (o.before.keep h.kept).before.state
  obtain ⟨path,cur⟩ := beginMembers_run o.entry (h.toPinned.cursor o guard) (congrArg (· + 8#64) h.work) word read
  have step := travel_beginMembers initial.pc l.state s
  have pins := step.pins h.toPinned cur.pc
  apply local_step path (by intro a; cases a)
  refine ⟨h.move pins (step.data) h.baseReg rfl rfl,wanted,small,by decide,?_,?_⟩
  · change l.state + 2096#64 = memberAt l 0
    simp [memberAt]
  · rfl

end Discv5.OnFindNode.ARM64
