import ImportedProofs.Discv5RequestEnd.RISCV64ReplyRule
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

variable {c : Driver p base l i book d code initial}

variable {a : Option Nat}

theorem find_rule (o : Start p base l i book d code initial)
    (w : Inv p base l i book d code initial .find s)
    (guard : Guard p base initial s)
    (host : NodeFind.RISCV64.RequestEndHost code p (node_findCall s base l.scratch.base (source initial)) (childPC base .node_find)) :
    Total (Step c) (Audit c) .find s (Inv p base l i book d code initial .check) := by
  obtain ⟨parent,purpose,⟨r,data⟩,prior⟩ := w
  obtain ⟨path,called,arg⟩ := approach_find o parent guard
  have before := data.keep called.setup.same
  have entry := find_entry o called arg before host
  obtain ⟨t,ys,run,_⟩ := RISCV64.discv5_node_find.equal.termination _ _ _ entry
  refine ⟨⟨_,t,.find path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | find alt length child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    obtain ⟨ret,result,next,stable⟩ :=
      find_post o parent called arg data purpose entry child
    exact ⟨.find called arg ⟨r,before⟩ purpose entry child,
      ret,result,purpose,⟨r,next⟩,prior.keep stable⟩

theorem remove_rule (o : Start p base l i book d code initial)
    (w : Inv p base l i book d code initial (.remove n) s)
    (guard : Guard p base initial s)
    (host : Requirements.NodeRemove.RISCV64.RequestEndHost code (removalMap p) (node_removeCall s base l.scratch.base (peerBase i n))) :
    Total (Step c) (Audit c) (.remove n) s (Inv p base l i book d code initial .removed) := by
  obtain ⟨parent,err,discard,purpose,hit,addr,data,prior⟩ := w
  obtain ⟨path,called,arg⟩ := approach_remove o parent guard
  have before := data.same addr o.space called.setup.same
  have entry := remove_entry o called arg addr before hit host
  obtain ⟨t,ys,run,_⟩ := (RISCV64.discv5_node_remove.equal.termination _ _ entry).1
  refine ⟨⟨_,t,.remove path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | remove alt length child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    obtain ⟨ret,written⟩ := remove_post o parent called arg addr data hit entry child
    refine ⟨.remove called arg addr hit before entry child,?_⟩
    rw [Inv,peer_result purpose hit,if_neg (not_not_intro err),if_pos discard]
    exact ⟨ret,.direct (prior.append written)⟩

theorem search_rule (o : Start p base l i book d code initial)
    (w : Inv p base l i book d code initial .search s)
    (guard : Guard p base initial s)
    (host : CandidateFind.RISCV64.RequestEndHost code p (candidate_findCall s base (lookupArea l i.lookup.lookup).base (source initial)) (childPC base .candidate_find)) :
    Total (Step c) (Audit c) .search s (Inv p base l i book d code initial .found) := by
  obtain ⟨parent,purpose,active,⟨r,data⟩,prior⟩ := w
  obtain ⟨path,called,arg⟩ := approach_search o parent guard
  have before := data.keep called.setup.same
  have entry := search_entry o called arg before purpose active host
  obtain ⟨t,ys,run,_⟩ := (RISCV64.discv5_candidate_find.equal.termination _ _ _ entry).1
  refine ⟨⟨_,t,.search path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | search alt length child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    obtain ⟨ret,result,next,stable⟩ :=
      search_post o parent called arg data purpose active entry child
    exact ⟨.search called arg ⟨r,before⟩ purpose active entry child,
      ret,result,purpose,active,⟨r,next⟩,prior.keep stable⟩

theorem advance_rule (o : Start p base l i book d code initial)
    (w : Inv p base l i book d code initial (.advance a) s)
    (guard : Guard p base initial s)
    (host : LookupAdvance.RISCV64.SeedHost (c.advance a (lookup_advanceCall s base l.scratch.base (lookupArea l (nextLookup i a).lookup).base))) :
    Total (Step c) (Audit c) (.advance a) s (Inv p base l i book d code initial .leave) := by
  obtain ⟨parent,purpose,active,chosen,data,prior⟩ := w
  obtain ⟨path,called,arg⟩ := approach_launch o parent guard
  have before := data.keep called.setup.same
  have entry := launch_entry o called arg before host
  obtain ⟨ys,t,run⟩ := entry.env.complete.1
  refine ⟨⟨_,t,.advance path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | advance alt length child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    refine ⟨.advance called arg before (prior.keep called.setup.same) chosen entry child,?_⟩
    rw [Inv,lookup_result purpose active chosen]
    exact launch_post parent called data prior entry child

end Discv5.RequestEnd.RISCV64
