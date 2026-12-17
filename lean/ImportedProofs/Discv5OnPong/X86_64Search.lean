import ImportedProofs.Discv5OnPong.X86_64ArgsC
namespace Discv5.OnPong.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

variable {c : Driver l i d code initial}

theorem find_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .find s) (guard : Guard initial s)
    (host : NodeFind.X86_64.RequestEndHost code (RequestEnd.X86_64.findGrant auth) (node_findCall initial.rip s)) :
    Total (Step c) (Audit auth c) .find s (Inv l i d code initial .findTest) := by
  have call : Handoff l code initial s (node_findCall initial.rip s) (childPC initial.rip .node_find) (sitePC initial.rip 83) :=
    find_handoff o w.1
  have arg : FindArgs l (indexOf i) (node_findCall initial.rip s) := find_args w
  obtain ⟨h,selected,seq,closed,req⟩ := w
  have path := node_find_call o.entry (h.cursor o guard) (o.child _)
  rw [h.sp] at path
  have data := (closed.keep call.setup.same).searchable o.before selected.hit
  have entry := find_entry o call arg (matched_valid selected.hit).1 data host
  obtain ⟨t,ys,run,_⟩ := (links.find.termination _ _ entry)
  refine ⟨⟨_,t,.find path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | find alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have ret := RequestEnd.X86_64.find_return entry child
    obtain ⟨pins,result,same⟩ := find_post o call arg data entry child
    have rseq := find_regs ret
    exact ⟨.find call arg data entry child,pins,selected,rseq.trans seq,closed.keep same,result⟩

end Discv5.OnPong.X86_64
