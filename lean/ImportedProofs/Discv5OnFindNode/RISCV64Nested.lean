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

theorem item_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial (.item j ds z) s) (guard : Guard p base initial s)
    (read : ∀ u, Kept s u → u.mem = s.mem → WordRead p u (location l i.query j+24#64))
    (host : ItemUInt.RISCV64.FindMapping (ReqidOut.RISCV64.layout p) (item_uintCall (itemAddressState base (num j) (origin l i.query) (num (subtreeRecords z)) s) base l.scratch.base) (childPC base .item_uint) code) :
    Total (Step c) (Audit c) (.item j z) s (Inv p base l i d code initial (.decode (j+subtreeRecords z) ds z)) := by
  obtain ⟨h,valid⟩ := w
  have loc : ((num j <<< 5) + origin l i.query)+24#64 = location l i.query j+24#64 := by
    rw [BitVec.add_comm (num j <<< 5),location_eq]
  have read' : ∀ u, Kept s u → u.mem = s.mem → WordRead p u (((num j <<< 5) + origin l i.query)+24#64) := by
    rw [loc]; exact read
  have word : mappedBytes (view p s) (((num j <<< 5) + origin l i.query)+24#64) 8 = (num (subtreeRecords z)) := by
    rw [loc,← view_word]
    exact (o.before.keep h.kept).decoded.child j z valid |>.1
  obtain ⟨path,kept⟩ := itemAddress_run guard h.toPinned.pc h.ix h.baseReg read' word
  have step := travel_itemAddress base (num j) (origin l i.query) (num (subtreeRecords z)) s
  have pins := step.pins h.toPinned (advance_pc _ _ _ _)
  have guard := Guard.follow guard kept step.mem
  have addr : (itemAddressState base (num j) (origin l i.query) (num (subtreeRecords z)) s).regs.get? .x11 = some (location l i.query j) := by
    simp (disch := decide) only [itemAddressState,advance_other,advance_here]
    rw [BitVec.add_comm,location_eq]
  have next : (itemAddressState base (num j) (origin l i.query) (num (subtreeRecords z)) s).regs.get? .x18 = some (num (j+subtreeRecords z)) := by
    simp (disch := decide) only [itemAddressState,advance_here,num_add]
  have before := h.move pins (step.data p) next (by simp (disch := decide) only [itemAddressState,advance_other]) (by simp (disch := decide) only [itemAddressState,advance_other]) (by simp (disch := decide) only [itemAddressState,advance_other])
  have data := o.before.keep before.kept
  obtain ⟨setup,entry⟩ := item_entry o pins data valid addr guard host
  have whole := path.append setup
  obtain ⟨t,ys',run,_⟩ := links.item.termination _ _ _ entry
  refine ⟨⟨_,t,.item whole rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | item alt len child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique whole len
    obtain ⟨back,same,carry,result⟩ := item_post o pins data valid addr entry child
    exact ⟨.item (item_handoff pins) (item_args o pins data valid addr)
      valid (before.kept.trans (unchanged_preserved (item_handoff pins).setup.same)) entry child,
      Parsing.resume o before back same carry,result⟩

theorem distance_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial (.distance ds n ys dist j) s) (guard : Guard p base initial s)
    (read : ∀ u, Kept s u → u.mem = s.mem → WordRead p u (l.scratch.base+8#64))
    (host : LogDistance.RISCV64.FindMapping (view p (log_distanceCall (localIdentityState base l.state s) base (memberAt l j))) (log_distanceCall (localIdentityState base l.state s) base (memberAt l j)) (childPC base .log_distance) code) :
    Total (Step c) (Audit c) (.distance j) s (Inv p base l i d code initial (.matchId ds n ys dist j)) := by
  obtain ⟨h,room,activeSlot⟩ := w
  have word : mappedBytes (view p s) (l.scratch.base+8#64) 8 = l.state := by
    rw [← view_word]
    exact (o.before.keep h.kept).before.state
  obtain ⟨path,kept⟩ := localIdentity_run guard h.toPinned.pc h.work read word
  have step := travel_localIdentity base l.state s
  have pins := step.pins h.toPinned (advance_pc _ _ _ _)
  have guard := Guard.follow guard kept step.mem
  have localId : (localIdentityState base l.state s).regs.get? .x10 = some (l.state+72#64) := by unfold localIdentityState; exact advance_here _ _ _ _ (by decide)
  have before := h.move pins (step.data p) ⟨(by simp (disch := decide) only [localIdentityState,advance_other]),(by simp (disch := decide) only [localIdentityState,advance_other]),(by simp (disch := decide) only [localIdentityState,advance_other]),(by simp (disch := decide) only [localIdentityState,advance_other]),(by simp (disch := decide) only [localIdentityState,advance_other]),(by simp (disch := decide) only [localIdentityState,advance_other])⟩
  have data := o.before.keep before.kept
  obtain ⟨setup,entry⟩ := log_entry o pins data h.fit activeSlot localId before.peer guard host
  have whole := path.append setup
  obtain ⟨t,ys',run,_⟩ := links.distance.termination _ _ _ entry
  refine ⟨⟨_,t,.distance whole rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | distance alt len child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique whole len
    obtain ⟨back,same,carry,result⟩ := log_post o pins data h.fit activeSlot localId before.peer entry child
    exact ⟨.distance (peer_handoff j pins) (log_args o pins data h.fit activeSlot localId before.peer)
      entry child,
      Scanning.resume o before back same carry,room,result⟩

end Discv5.OnFindNode.RISCV64
