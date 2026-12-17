import ImportedProofs.Discv5OnFindNode.ARM64Handoff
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

theorem count_entry {c : NodesPack.ARM64.Driver l (borrow l code) (measure l i) d} (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.pc 91) s)
    (size : s.readReg64 (.gpr 23) = (measure l i).hi)
    (data : NodesPack.InputAt l (measure l i) d s.mem)
    (host : NodesPack.ARM64.FindHost code c (nodes_packCall initial.pc s) 0)
    (guard : Guard initial s) :
    Replay initial.pc (continuation initial) s (nodes_packEvents initial.pc) (nodes_packCall initial.pc s) ∧
    NodesPack.ARM64.Boundary c (nodes_packCall initial.pc s) 0 := by
  have call := count_handoff h
  refine ⟨nodes_pack_call o.entry (h.cursor o guard),launch_entry o call ?_ host⟩
  refine ⟨h.work,size,rfl,rfl,rfl,data.transfer call.setup.same⟩

theorem count_post {c : NodesPack.ARM64.Driver l (borrow l code) (measure l i) d} {es}
    (h : Pinned l code initial (sitePC initial.pc 91) s)
    (size : s.readReg64 (.gpr 23) = (measure l i).hi)
    (data : NodesPack.InputAt l (measure l i) d s.mem)
    (entry : NodesPack.ARM64.Boundary c (nodes_packCall initial.pc s) 0)
    (run : NodesPack.ARM64.Execution c (nodes_packCall initial.pc s) 0 es t) :
    Pinned l code initial (sitePC initial.pc 96) t ∧
    t.readReg64 (.gpr 23) = (response l i).hi ∧
    t.readReg64 (.gpr 0) = (response l i).total ∧
    NodesPack.InputAt l (response l i) d t.mem ∧ Unchanged l s.mem t.mem := by
  have call := count_handoff h
  obtain ⟨_,res,_,chain,same⟩ := links.pack.reference l d (measure l i)
    (borrow l code) c _ 0 entry es t run
  have keep := call.setup.same.trans (same rfl)
  refine ⟨call.resume res.abi res.text,?_,res.packets,count_to_send data keep,keep⟩
  exact (res.abi.saved 23 (by decide) (by decide)).trans size

theorem send_entry {c : NodesPack.ARM64.Driver l (borrow l code) (response l i) d} (o : Start l i d code initial)
    (h : Pinned l code initial (sitePC initial.pc 96) s)
    (size : s.readReg64 (.gpr 23) = (response l i).hi)
    (out : s.readReg64 (.gpr 0) = (response l i).total)
    (data : NodesPack.InputAt l (response l i) d s.mem)
    (host : NodesPack.ARM64.FindHost code c (nodes_pack_4Call initial.pc s) 1)
    (guard : Guard initial s) :
    Replay initial.pc (continuation initial) s (nodes_pack_4Events initial.pc) (nodes_pack_4Call initial.pc s) ∧
    NodesPack.ARM64.Boundary c (nodes_pack_4Call initial.pc s) 1 := by
  have call := send_handoff h
  refine ⟨nodes_pack_4_call o.entry (h.cursor o guard),launch_entry o call ?_ host⟩
  refine ⟨h.work,size,rfl,out,rfl,data.transfer call.setup.same⟩

theorem send_post {c : NodesPack.ARM64.Driver l (borrow l code) (response l i) d} {es}
    (h : Pinned l code initial (sitePC initial.pc 96) s)
    (entry : NodesPack.ARM64.Boundary c (nodes_pack_4Call initial.pc s) 1)
    (run : NodesPack.ARM64.Execution c (nodes_pack_4Call initial.pc s) 1 es t) :
    Pinned l code initial (sitePC initial.pc 101) t ∧
    NodesPack.Settlement l (NodesPack.orders 1 (response l i) d) (nodes_pack_4Call initial.pc s).mem t.mem := by
  have call := send_handoff h
  obtain ⟨_,res,_,chain,same⟩ := links.pack.reference l d (response l i)
    (borrow l code) c _ 1 entry es t run
  exact ⟨call.resume res.abi res.text,chain⟩

end Discv5.OnFindNode.ARM64
