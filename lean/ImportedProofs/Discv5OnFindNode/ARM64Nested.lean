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

theorem item_rule (o : Start l i d code initial)
    (w : Inv l i d code initial (.item j ds z) s) (guard : Guard initial s)
    (read : s.mem.canRead (location l i.query j+24#64) 8 = true)
    (host : ItemUInt.ARM64.FindMapping (item_uintCall initial.pc (itemAddressState initial.pc (num (subtreeRecords z)) s)) code) :
    Total (Step c) (Audit c) (.item j z) s (Inv l i d code initial (.decode (j+subtreeRecords z) ds z)) := by
  obtain ⟨h,valid⟩ := w
  have loc : (s.readReg64 (.gpr 27) + (s.readReg64 (.gpr 20) <<< 5))+24#64 = location l i.query j+24#64 := by
    rw [h.ix,h.baseReg,location_eq]
  have word : s.mem.read64 (location l i.query j+24#64) = (num (subtreeRecords z)) := by
    exact (o.before.keep h.kept).decoded.child j z valid |>.1
  obtain ⟨path,cur⟩ := itemAddress_run o.entry (h.toPinned.cursor o guard) loc word read
  have step := travel_itemAddress initial.pc (num (subtreeRecords z)) s
  have pins := step.pins h.toPinned cur.pc
  have guard := Guard.follow guard step.mem
  have addr : (itemAddressState initial.pc (num (subtreeRecords z)) s).readReg64 (.gpr 1) = location l i.query j := by
    change s.readReg64 (.gpr 27) + (s.readReg64 (.gpr 20) <<< 5) = _
    rw [h.ix,h.baseReg,location_eq]
  have next : (itemAddressState initial.pc (num (subtreeRecords z)) s).readReg64 (.gpr 20) = num (j+subtreeRecords z) := by
    change s.readReg64 (.gpr 20) + num (subtreeRecords z) = _
    rw [h.ix,num_add]
  have before := h.move pins (step.data) next rfl rfl rfl
  have data := o.before.keep before.kept
  obtain ⟨setup,entry⟩ := item_entry o pins data valid addr guard host
  have whole := path.append setup
  obtain ⟨t,ys',run,_⟩ := links.item.termination _ entry
  refine ⟨⟨_,t,.item whole rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | item alt len child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique whole len
    obtain ⟨back,same,carry,result⟩ := item_post o pins data valid addr entry child
    exact ⟨.item (item_handoff pins) (item_args o pins data valid addr)
      valid (before.kept.trans (unchanged_preserved (item_handoff pins).setup.same)) entry child,
      Parsing.resume o before back same carry,result⟩

theorem distance_rule (o : Start l i d code initial)
    (w : Inv l i d code initial (.distance ds n ys dist j) s) (guard : Guard initial s)
    (read : s.mem.canRead (l.scratch.base+8#64) 8 = true)
    (host : LogDistance.ARM64.FindMapping (log_distanceCall initial.pc (localIdentityState initial.pc l.state s)) code) :
    Total (Step c) (Audit c) (.distance j) s (Inv l i d code initial (.matchId ds n ys dist j)) := by
  obtain ⟨h,room,activeSlot⟩ := w
  have word : s.mem.read64 (l.scratch.base+8#64) = l.state := by
    exact (o.before.keep h.kept).before.state
  obtain ⟨path,cur⟩ := localIdentity_run o.entry (h.toPinned.cursor o guard) (congrArg (· + 8#64) h.work) word read
  have step := travel_localIdentity initial.pc l.state s
  have pins := step.pins h.toPinned cur.pc
  have guard := Guard.follow guard step.mem
  have localId : (localIdentityState initial.pc l.state s).readReg64 (.gpr 0) = l.state+72#64 := rfl
  have before := h.move pins (step.data) ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have data := o.before.keep before.kept
  obtain ⟨setup,entry⟩ := log_entry o pins data h.fit activeSlot localId before.peer guard host
  have whole := path.append setup
  obtain ⟨t,ys',run,_⟩ := links.distance.termination _ entry
  refine ⟨⟨_,t,.distance whole rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | distance alt len child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique whole len
    obtain ⟨back,same,carry,result⟩ := log_post o pins data h.fit activeSlot localId before.peer entry child
    exact ⟨.distance (peer_handoff pins) (log_args o pins data h.fit activeSlot localId before.peer)
      entry child,
      Scanning.resume o before back same carry,room,result⟩

end Discv5.OnFindNode.ARM64
