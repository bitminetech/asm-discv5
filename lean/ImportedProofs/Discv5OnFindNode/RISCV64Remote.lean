import ImportedProofs.Discv5OnFindNode.RISCV64Follow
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

theorem remote_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial (.remote ds n ys dist) s) (guard : Guard p base initial s)
    (read : ∀ u, Kept s u → u.mem = s.mem → WordRead p u (l.scratch.base+8#64)) :
    Total (Step c) (Audit c) (.body .remote) s (Inv p base l i d code initial (.scan ds n ys dist 0)) := by
  obtain ⟨h,wanted,small,_⟩ := w
  have word : mappedBytes (view p s) (l.scratch.base+8#64) 8 = l.state := by
    rw [← view_word]
    exact (o.before.keep h.kept).before.state
  obtain ⟨path,_⟩ := beginMembers_run guard h.toPinned.pc h.work read word
  have step := travel_beginMembers base l.state s
  have pins := step.pins h.toPinned (advance_pc _ _ _ _)
  apply local_step path (by intro a; cases a)
  refine ⟨h.move pins (step.data p) (by simp (disch := decide) only [beginMembersState,advance_other]; exact h.baseReg) (by simp (disch := decide) only [beginMembersState,advance_other]) (by simp (disch := decide) only [beginMembersState,advance_other]),?_,small,by decide,?_,?_⟩
  · unfold Wanted
    simp (disch := decide) only [beginMembersState,advance_other]
    exact wanted
  · simp (disch := decide) only [beginMembersState,advance_other,advance_here]
    simp [memberAt]
  · unfold beginMembersState
    exact advance_here _ _ _ _ (by decide)

end Discv5.OnFindNode.RISCV64
