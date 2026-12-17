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

theorem remote_rule (o : Start l i d code initial)
    (w : Inv l i d code initial (.remote ds n ys dist) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .remote) s (Inv l i d code initial (.scan ds n ys dist 0)) := by
  obtain ⟨h,wanted,small,_⟩ := w
  have word : s.mem.readSize .q (l.scratch.base+8#64) = l.state := by
    rw [byteView_read64]
    exact (o.before.keep h.kept).before.state
  obtain ⟨path,cur⟩ := beginMembers_run o.entry (h.toPinned.cursor o guard) (congrArg (· + 8#64) h.work) word
  have step := travel_beginMembers initial.rip l.state s
  have pins := step.pins h.toPinned cur.pc
  apply local_step path (by intro a; cases a)
  refine ⟨h.move pins (step.data) h.baseReg rfl rfl,wanted,small,by decide,?_,?_⟩
  · change l.state + 2096#64 = memberAt l 0
    simp [memberAt]
  · rfl

end Discv5.OnFindNode.X86_64
