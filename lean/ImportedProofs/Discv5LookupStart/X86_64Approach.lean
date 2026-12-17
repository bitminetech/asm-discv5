import ImportedProofs.Discv5LookupStart.X86_64Handoff
namespace Discv5.LookupStart.X86_64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem approach_emit (o : Start l i book d code initial) (h : Pinned l code initial (sitePC initial.rip 17) s)
    (guard : Guard initial s) :
    let u := emit_doneCall initial.rip s
    Replay initial.rip (continuation initial) s (emit_doneEvents initial.rip s.regs.rsp) u ∧
      Handoff l code s u (childPC initial.rip .emit_done) (sitePC initial.rip 21) ∧ DoneArgs l initial u :=
  ⟨emit_done_call o.entry (h.cursor o guard) (o.child .emit_done),emit_handoff o h⟩

theorem approach_zero (o : Start l i book d code initial) (h : Selected l code initial k (sitePC initial.rip 22) s)
    (guard : Guard initial s) :
    let u := zeroCall initial.rip s
    Replay initial.rip (continuation initial) s (zeroEvents initial.rip s.regs.rsp) u ∧
      Handoff l code s u (childPC initial.rip .zero) (sitePC initial.rip 25) ∧ ZeroArgs l k u :=
  ⟨zero_call o.entry (h.toPinned.cursor o guard) (o.child .zero),zero_handoff o h⟩

theorem approach_copy (o : Start l i book d code initial) (h : Selected l code initial k (sitePC initial.rip 25) s)
    (guard : Guard initial s) :
    let u := copyCall initial.rip s
    Replay initial.rip (continuation initial) s (copyEvents initial.rip s.regs.rsp) u ∧
      Handoff l code s u (childPC initial.rip .copy) (sitePC initial.rip 29) ∧ CopyArgs l k initial u :=
  ⟨copy_call o.entry (h.toPinned.cursor o guard) (o.child .copy),copy_handoff o h⟩

theorem approach_insert (o : Start l i book d code initial) (h : Scan l code initial k n (sitePC initial.rip 35) s)
    (guard : Guard initial s) :
    let u := candidate_insertCall initial.rip s
    Replay initial.rip (continuation initial) s (candidate_insertEvents initial.rip s.regs.rsp) u ∧
      Handoff l code s u (childPC initial.rip .candidate_insert) (sitePC initial.rip 39) ∧ InsertArgs l k n u :=
  ⟨candidate_insert_call o.entry (h.toPinned.cursor o guard) (o.child .candidate_insert),insert_handoff o h⟩

theorem approach_launch (o : Start l i book d code initial) (h : Selected l code initial k (sitePC initial.rip 42) s)
    (guard : Guard initial s) :
    let u := lookup_advanceCall initial.rip s
    Replay initial.rip (continuation initial) s (lookup_advanceEvents initial.rip s.regs.rsp) u ∧
      Handoff l code s u (childPC initial.rip .lookup_advance) (sitePC initial.rip 45) ∧ LaunchArgs l k u :=
  ⟨lookup_advance_call o.entry (h.toPinned.cursor o guard) (o.child .lookup_advance),launch_handoff o h⟩

end Discv5.LookupStart.X86_64
