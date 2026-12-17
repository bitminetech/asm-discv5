import ImportedProofs.Discv5OnFindNode.X86_64Handoff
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

variable {auth : MsgFinish.X86_64.Authority}

theorem count_entry {c : NodesPack.X86_64.Driver l (borrow l code) (measure l i) d} (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 82) s)
    (size : s.regs.r13 = (measure l i).hi)
    (data : NodesPack.InputAt l (measure l i) d (byteView s.mem))
    (host : NodesPack.X86_64.FindHost code auth c (nodes_packCall initial.rip s) 0)
    (guard : Guard initial s) :
    Replay initial.rip (continuation initial) s (nodes_packEvents initial.rip s.regs.rsp) (nodes_packCall initial.rip s) ∧
    NodesPack.X86_64.Boundary auth c (nodes_packCall initial.rip s) 0 := by
  have call := count_handoff o h
  refine ⟨nodes_pack_call o.entry (h.cursor o guard) (o.child _),launch_entry o call ?_ host⟩
  refine ⟨h.work,size,rfl,rfl,rfl,data.transfer call.setup.same⟩

theorem count_post {c : NodesPack.X86_64.Driver l (borrow l code) (measure l i) d} {es} (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 82) s)
    (size : s.regs.r13 = (measure l i).hi)
    (data : NodesPack.InputAt l (measure l i) d (byteView s.mem))
    (entry : NodesPack.X86_64.Boundary auth c (nodes_packCall initial.rip s) 0)
    (run : NodesPack.X86_64.Execution c (nodes_packCall initial.rip s) 0 es t) :
    Pinned l code initial (sitePC initial.rip 87) t ∧
    t.regs.r13 = (response l i).hi ∧
    t.regs.rax = (response l i).total ∧
    NodesPack.InputAt l (response l i) d (byteView t.mem) ∧ Unchanged l (byteView s.mem) (byteView t.mem) := by
  have call := count_handoff o h
  obtain ⟨_,res,_,chain,same⟩ := links.pack.reference auth l d (measure l i)
    (borrow l code) c _ 0 entry es t run
  have keep := call.setup.same.trans (same rfl)
  refine ⟨call.resume res.abi res.text,?_,res.packets,count_to_send data keep,keep⟩
  exact res.abi.saved.2.2.2.1.trans size

theorem send_entry {c : NodesPack.X86_64.Driver l (borrow l code) (response l i) d} (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 87) s)
    (size : s.regs.r13 = (response l i).hi)
    (out : s.regs.rax = (response l i).total)
    (data : NodesPack.InputAt l (response l i) d (byteView s.mem))
    (host : NodesPack.X86_64.FindHost code auth c (nodes_pack_4Call initial.rip s) 1)
    (guard : Guard initial s) :
    Replay initial.rip (continuation initial) s (nodes_pack_4Events initial.rip s.regs.rsp) (nodes_pack_4Call initial.rip s) ∧
    NodesPack.X86_64.Boundary auth c (nodes_pack_4Call initial.rip s) 1 := by
  have call := send_handoff o h
  refine ⟨nodes_pack_4_call o.entry (h.cursor o guard) (o.child _),launch_entry o call ?_ host⟩
  refine ⟨h.work,size,rfl,out,rfl,data.transfer call.setup.same⟩

theorem send_post {c : NodesPack.X86_64.Driver l (borrow l code) (response l i) d} {es} (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.rip 87) s)
    (entry : NodesPack.X86_64.Boundary auth c (nodes_pack_4Call initial.rip s) 1)
    (run : NodesPack.X86_64.Execution c (nodes_pack_4Call initial.rip s) 1 es t) :
    Pinned l code initial (sitePC initial.rip 92) t ∧
    NodesPack.Settlement l (NodesPack.orders 1 (response l i) d) (byteView (nodes_pack_4Call initial.rip s).mem) (byteView t.mem) := by
  have call := send_handoff o h
  obtain ⟨_,res,_,chain,same⟩ := links.pack.reference auth l d (response l i)
    (borrow l code) c _ 1 entry es t run
  exact ⟨call.resume res.abi res.text,chain⟩

end Discv5.OnFindNode.X86_64
