import ImportedProofs.Discv5RequestEnd.X86_64Handoff
namespace Discv5.RequestEnd.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem approach_find (o : Start l i book d code initial) (h : Pinned l code initial (sitePC initial.rip 14) s)
    (guard : Guard initial s) :
    let u := node_findCall initial.rip s
    Replay initial.rip (continuation initial) s (node_findEvents initial.rip s.regs.rsp) u ∧
      Handoff l code s u (childPC initial.rip .node_find) (sitePC initial.rip 17) ∧ FindArgs l initial u :=
  ⟨node_find_call o.entry (h.cursor o guard) (o.child .node_find),find_handoff o h⟩

theorem approach_remove (o : Start l i book d code initial) (h : Located l code initial q (sitePC initial.rip 35) s)
    (guard : Guard initial s) :
    let u := node_removeCall initial.rip s
    Replay initial.rip (continuation initial) s (node_removeEvents initial.rip s.regs.rsp) u ∧
      Handoff l code s u (childPC initial.rip .node_remove) (sitePC initial.rip 38) ∧ RemoveArgs l q u :=
  ⟨node_remove_call o.entry (h.toPinned.cursor o guard) (o.child .node_remove),remove_handoff o h⟩

theorem approach_search (o : Start l i book d code initial) (h : Located l code initial (lookupArea l k).base (sitePC initial.rip 47) s)
    (guard : Guard initial s) :
    let u := candidate_findCall initial.rip s
    Replay initial.rip (continuation initial) s (candidate_findEvents initial.rip s.regs.rsp) u ∧
      Handoff l code s u (childPC initial.rip .candidate_find) (sitePC initial.rip 50) ∧ SearchArgs l k initial u :=
  ⟨candidate_find_call o.entry (h.toPinned.cursor o guard) (o.child .candidate_find),search_handoff o h⟩

theorem approach_launch (o : Start l i book d code initial) (h : Located l code initial (lookupArea l k).base (sitePC initial.rip 57) s)
    (guard : Guard initial s) :
    let u := lookup_advanceCall initial.rip s
    Replay initial.rip (continuation initial) s (lookup_advanceEvents initial.rip s.regs.rsp) u ∧
      Handoff l code s u (childPC initial.rip .lookup_advance) (sitePC initial.rip 60) ∧ LaunchArgs l k u :=
  ⟨lookup_advance_call o.entry (h.toPinned.cursor o guard) (o.child .lookup_advance),launch_handoff o h⟩

end Discv5.RequestEnd.X86_64
