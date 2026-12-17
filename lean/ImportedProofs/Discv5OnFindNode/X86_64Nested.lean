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

theorem item_rule (o : Start l i d code initial)
    (w : Inv l i d code initial (.item j ds z) s) (guard : Guard initial s)
    (host : ItemUInt.X86_64.FindMapping (itemAuthority auth) (item_uintCall initial.rip (itemAddressState initial.rip (num (subtreeRecords z)) s)) code) :
    Total (Step c) (Audit auth c) (.item j z) s (Inv l i d code initial (.decode (j+subtreeRecords z) ds z)) := by
  obtain ⟨h,valid⟩ := w
  have loc : ((s.regs.rbx <<< 5) + s.regs.r14)+24#64 = location l i.query j+24#64 := by
    rw [h.ix,h.baseReg,BitVec.add_comm (num j <<< 5),location_eq]
  have word : s.mem.readSize .q (location l i.query j+24#64) = (num (subtreeRecords z)) := by
    rw [byteView_read64]
    exact (o.before.keep h.kept).decoded.child j z valid |>.1
  obtain ⟨path,cur⟩ := itemAddress_run o.entry (h.toPinned.cursor o guard) loc word
  have step := travel_itemAddress initial.rip (num (subtreeRecords z)) s
  have pins := step.pins h.toPinned cur.pc
  have guard := Guard.follow guard step.mem
  have addr : (itemAddressState initial.rip (num (subtreeRecords z)) s).regs.rsi = location l i.query j := by
    change (s.regs.rbx <<< 5) + s.regs.r14 = _
    rw [h.ix,h.baseReg,BitVec.add_comm,location_eq]
  have next : (itemAddressState initial.rip (num (subtreeRecords z)) s).regs.rbx = num (j+subtreeRecords z) := by
    change s.regs.rbx + num (subtreeRecords z) = _
    rw [h.ix,num_add]
  have before := h.move pins (step.data) next rfl rfl rfl
  have data := o.before.keep before.kept
  obtain ⟨setup,entry⟩ := item_entry o pins data valid addr guard host
  rw [pins.sp] at setup
  have whole := path.append setup
  obtain ⟨t,ys',run,_⟩ := links.item.termination _ _ entry
  refine ⟨⟨_,t,.item whole rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | item alt len child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique whole len
    obtain ⟨back,same,carry,result⟩ := item_post o pins data valid addr entry child
    exact ⟨.item (item_handoff o pins) (item_args o pins data valid addr)
      valid (before.kept.trans (unchanged_preserved (item_handoff o pins).setup.same)) entry child,
      Parsing.resume o before back same carry,result⟩

theorem distance_rule (o : Start l i d code initial)
    (w : Inv l i d code initial (.distance ds n ys dist j) s) (guard : Guard initial s)
    (host : LogDistance.X86_64.FindMapping (logAuthority auth) (log_distanceCall initial.rip (localIdentityState initial.rip l.state s)) code) :
    Total (Step c) (Audit auth c) (.distance j) s (Inv l i d code initial (.matchId ds n ys dist j)) := by
  obtain ⟨h,room,activeSlot⟩ := w
  have word : s.mem.readSize .q (l.scratch.base+8#64) = l.state := by
    rw [byteView_read64]
    exact (o.before.keep h.kept).before.state
  obtain ⟨path,cur⟩ := localIdentity_run o.entry (h.toPinned.cursor o guard) (congrArg (· + 8#64) h.work) word
  have step := travel_localIdentity initial.rip l.state s
  have pins := step.pins h.toPinned cur.pc
  have guard := Guard.follow guard step.mem
  have localId : (localIdentityState initial.rip l.state s).regs.rdi = l.state+72#64 := rfl
  have before := h.move pins (step.data) ⟨rfl,rfl,rfl,rfl,rfl⟩
  have data := o.before.keep before.kept
  obtain ⟨setup,entry⟩ := log_entry o pins data h.fit activeSlot localId before.peer guard host
  rw [pins.sp] at setup
  have whole := path.append setup
  obtain ⟨t,ys',run,_⟩ := links.distance.termination _ _ entry
  refine ⟨⟨_,t,.distance whole rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | distance alt len child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique whole len
    obtain ⟨back,same,carry,result⟩ := log_post o pins data h.fit activeSlot localId before.peer entry child
    exact ⟨.distance (peer_handoff o pins) (log_args o pins data h.fit activeSlot localId before.peer)
      entry child,
      Scanning.resume o before back same carry,room,result⟩

end Discv5.OnFindNode.X86_64
