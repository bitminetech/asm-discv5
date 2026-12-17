import ImportedProofs.Discv5OnPong.ARM64ArgsC
namespace Discv5.OnPong.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

variable {c : Driver l i d code initial}

theorem find_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .find s) (guard : Guard initial s)
    (host : NodeFind.ARM64.RequestEndHost code (node_findCall initial.pc s)) :
    Total (Step c) (Audit c) .find s (Inv l i d code initial .findTest) := by
  have call : Handoff l code initial s (node_findCall initial.pc s) (childPC initial.pc .node_find) (sitePC initial.pc 81) :=
    find_handoff w.1
  have arg : FindArgs l (indexOf i) (node_findCall initial.pc s) := find_args w
  obtain ⟨h,selected,seq,closed,req⟩ := w
  have path := node_find_call o.entry (h.cursor o guard)
  have data := (closed.keep call.setup.same).searchable o.before selected.hit
  have entry := find_entry o call arg (matched_valid selected.hit).1 data host
  obtain ⟨t,ys,run,_⟩ := (links.find.termination _ entry)
  refine ⟨⟨_,t,.find path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | find alt count child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path count
    have ret := RequestEnd.ARM64.find_return entry child
    obtain ⟨pins,result,same⟩ := find_post o call arg data entry child
    have rseq := find_regs ret
    exact ⟨.find call arg data entry child,pins,selected,rseq.trans seq,closed.keep same,result⟩

end Discv5.OnPong.ARM64
