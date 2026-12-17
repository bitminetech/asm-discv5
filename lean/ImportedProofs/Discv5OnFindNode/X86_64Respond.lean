import ImportedProofs.Discv5OnFindNode.X86_64Audit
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

theorem measure_rule (o : Start l i d code initial) (w : Inv l i d code initial .measure s)
    (guard : Guard initial s)
    (host : NodesPack.X86_64.FindHost code auth c.measure (nodes_packCall initial.rip s) 0) :
    Total (Step c) (Audit auth c) .measure s (Inv l i d code initial .send) := by
  obtain ⟨h,size,data,kept,⟨ys,chosen,cells⟩⟩ := w
  obtain ⟨path,entry⟩ := count_entry o h size data host guard
  rw [h.sp] at path
  obtain ⟨es,t,run⟩ := (links.pack.termination auth l d _ (borrow l code) c.measure _ 0 entry).1
  refine ⟨⟨_,t,.measure path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | measure alt len child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path len
    have args := entry.env.origin
    have call := count_handoff o h
    refine ⟨.measure call ⟨args.work,args.count,args.mode,args.total,args.zero,args.data⟩
      entry child,?_⟩
    have bound := selected_size i
    rw [chosen,Option.getD_some] at bound
    obtain ⟨pins,next,total,input,same⟩ := count_post o h size data entry child
    exact ⟨pins,next,total,input,kept.trans (unchanged_preserved same),ys,chosen,
      Choices.keep o.before.valid bound cells (unchanged_scratch same o.before.valid)⟩

theorem send_rule (o : Start l i d code initial) (w : Inv l i d code initial .send s)
    (guard : Guard initial s)
    (host : NodesPack.X86_64.FindHost code auth c.send (nodes_pack_4Call initial.rip s) 1) :
    Total (Step c) (Audit auth c) .send s (Inv l i d code initial .leave) := by
  obtain ⟨h,size,out,data,kept,⟨ys,chosen,cells⟩⟩ := w
  obtain ⟨path,entry⟩ := send_entry o h size out data host guard
  rw [h.sp] at path
  obtain ⟨es,t,run⟩ := (links.pack.termination auth l d _ (borrow l code) c.send _ 1 entry).1
  refine ⟨⟨_,t,.send path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | send alt len child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path len
    have args := entry.env.origin
    have call := send_handoff o h
    refine ⟨.send call ⟨args.work,args.count,args.mode,args.total,args.zero,args.data⟩
      (kept.trans (unchanged_preserved call.setup.same)) entry child,?_⟩
    have bound := selected_size i
    rw [chosen,Option.getD_some] at bound
    obtain ⟨pins,chain⟩ := send_post o h entry child
    have same := call.setup.same
    exact ⟨pins,sent chosen (kept.trans (unchanged_preserved same))
      (Choices.keep o.before.valid bound cells (unchanged_scratch same o.before.valid)) chain⟩

end Discv5.OnFindNode.X86_64
