import ImportedProofs.Discv5LookupStart.RISCV64Handoff
noncomputable section

namespace Discv5.LookupStart.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem approach_emit (o : Start p base l i book d code initial) (h : Pinned p base l code initial (sitePC base 26) s)
    (guard : Guard p base initial s) :
    let u := emit_doneCall s base l.scratch.base (source initial)
    BodyReplay base (link initial) s (emit_doneEvents base) u ∧
      Handoff p l code s u (childPC base .emit_done) (sitePC base 30) ∧ DoneArgs l initial u :=
  ⟨(emit_done_call guard h.pc h.work h.target (o.aligned .emit_done)).1,emit_handoff o h⟩

theorem approach_zero (o : Start p base l i book d code initial) (h : Selected p base l code initial k (sitePC base 31) s)
    (guard : Guard p base initial s) :
    let u := zeroCall s base (lookupArea l k).base
    BodyReplay base (link initial) s (zeroEvents base) u ∧
      Handoff p l code s u (childPC base .zero) (sitePC base 34) ∧ ZeroArgs l k u :=
  ⟨(zero_call guard h.pc h.loc (o.aligned .zero)).1,zero_handoff o h⟩

theorem approach_copy (o : Start p base l i book d code initial) (h : Selected p base l code initial k (sitePC base 34) s)
    (guard : Guard p base initial s) :
    let u := copyCall s base (lookupArea l k).base (source initial)
    BodyReplay base (link initial) s (copyEvents base) u ∧
      Handoff p l code s u (childPC base .copy) (sitePC base 38) ∧ CopyArgs l k initial u :=
  ⟨(copy_call guard h.pc h.loc h.target (o.aligned .copy)).1,copy_handoff o h⟩

theorem approach_insert (o : Start p base l i book d code initial) (h : Scan p base l code initial k n (sitePC base 48) s)
    (guard : Guard p base initial s) :
    let u := candidate_insertCall s base l.scratch.base (lookupArea l k).base (memberArea l n).base
    BodyReplay base (link initial) s (candidate_insertEvents base) u ∧
      Handoff p l code s u (childPC base .candidate_insert) (sitePC base 52) ∧ InsertArgs l k n u :=
  ⟨(candidate_insert_call guard h.pc h.work h.loc h.node (o.aligned .candidate_insert)).1,insert_handoff o h⟩

theorem approach_launch (o : Start p base l i book d code initial) (h : Selected p base l code initial k (sitePC base 55) s)
    (guard : Guard p base initial s) :
    let u := lookup_advanceCall s base l.scratch.base (lookupArea l k).base
    BodyReplay base (link initial) s (lookup_advanceEvents base) u ∧
      Handoff p l code s u (childPC base .lookup_advance) (sitePC base 58) ∧ LaunchArgs l k u :=
  ⟨(lookup_advance_call guard h.pc h.work h.loc (o.aligned .lookup_advance)).1,launch_handoff o h⟩

end Discv5.LookupStart.RISCV64
