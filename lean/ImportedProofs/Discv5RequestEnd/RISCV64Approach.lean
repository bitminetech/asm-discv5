import ImportedProofs.Discv5RequestEnd.RISCV64Handoff
noncomputable section

namespace Discv5.RequestEnd.RISCV64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

theorem approach_find (o : Start p base l i book d code initial) (h : Pinned p base l code initial (sitePC base 21) s)
    (guard : Guard p base initial s) :
    let u := node_findCall s base l.scratch.base (source initial)
    BodyReplay base (link initial) s (node_findEvents base) u ∧
      Handoff p l code s u (childPC base .node_find) (sitePC base 24) ∧ FindArgs l initial u :=
  ⟨(node_find_call guard h.pc h.work h.target (o.aligned .node_find)).1,find_handoff o h⟩

theorem approach_remove (o : Start p base l i book d code initial) (h : Located p base l code initial q (sitePC base 41) s)
    (guard : Guard p base initial s) :
    let u := node_removeCall s base l.scratch.base q
    BodyReplay base (link initial) s (node_removeEvents base) u ∧
      Handoff p l code s u (childPC base .node_remove) (sitePC base 44) ∧ RemoveArgs l q u :=
  ⟨(node_remove_call guard h.pc h.work h.loc (o.aligned .node_remove)).1,remove_handoff o h⟩

theorem approach_search (o : Start p base l i book d code initial) (h : Located p base l code initial (lookupArea l k).base (sitePC base 57) s)
    (guard : Guard p base initial s) :
    let u := candidate_findCall s base (lookupArea l k).base (source initial)
    BodyReplay base (link initial) s (candidate_findEvents base) u ∧
      Handoff p l code s u (childPC base .candidate_find) (sitePC base 60) ∧ SearchArgs l k initial u :=
  ⟨(candidate_find_call guard h.pc h.loc h.target (o.aligned .candidate_find)).1,search_handoff o h⟩

theorem approach_launch (o : Start p base l i book d code initial) (h : Located p base l code initial (lookupArea l k).base (sitePC base 65) s)
    (guard : Guard p base initial s) :
    let u := lookup_advanceCall s base l.scratch.base (lookupArea l k).base
    BodyReplay base (link initial) s (lookup_advanceEvents base) u ∧
      Handoff p l code s u (childPC base .lookup_advance) (sitePC base 68) ∧ LaunchArgs l k u :=
  ⟨(lookup_advance_call guard h.pc h.work h.loc (o.aligned .lookup_advance)).1,launch_handoff o h⟩

end Discv5.RequestEnd.RISCV64
