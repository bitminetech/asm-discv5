import ImportedProofs.Discv5RequestEnd.X86_64ReplyRule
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

variable {c : Driver l i book d code initial}

variable {a : Option Nat}

theorem find_rule (o : Start l i book d code initial)
    (w : Inv l i book d code initial .find s)
    (guard : Guard initial s)
    (host : NodeFind.X86_64.RequestEndHost code (findGrant auth) (node_findCall initial.rip s)) :
    Total (Step c) (Audit auth c) .find s (Inv l i book d code initial .check) := by
  obtain ⟨parent,purpose,⟨r,data⟩,prior⟩ := w
  obtain ⟨path,called,arg⟩ := approach_find o parent guard
  rw [parent.sp] at path
  have before := data.keep called.setup.same
  have entry := find_entry o parent called arg before host
  obtain ⟨t,ys,run,_⟩ := X86_64.discv5_node_find.equal.termination _ _ entry
  refine ⟨⟨_,t,.find path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | find alt length child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    obtain ⟨ret,result,next,stable⟩ :=
      find_post o parent called arg data purpose entry child
    exact ⟨.find called arg ⟨r,before⟩ purpose entry child,
      ret,result,purpose,⟨r,next⟩,prior.keep stable⟩

theorem remove_rule (o : Start l i book d code initial)
    (w : Inv l i book d code initial (.remove n) s)
    (guard : Guard initial s)
    (host : Requirements.NodeRemove.X86_64.RequestEndHost code (removeGrant auth) (node_removeCall initial.rip s)) :
    Total (Step c) (Audit auth c) (.remove n) s (Inv l i book d code initial .removed) := by
  obtain ⟨parent,err,discard,purpose,hit,addr,data,prior⟩ := w
  obtain ⟨path,called,arg⟩ := approach_remove o parent guard
  rw [parent.sp] at path
  have before := data.same addr o.space called.setup.same
  have entry := remove_entry o parent called arg addr before hit host
  obtain ⟨t,ys,run,_⟩ := (X86_64.discv5_node_remove.equal.termination _ _ entry).1
  refine ⟨⟨_,t,.remove path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | remove alt length child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    obtain ⟨ret,written⟩ := remove_post o parent called arg addr data hit entry child
    refine ⟨.remove called arg addr hit before entry child,?_⟩
    rw [Inv,peer_result purpose hit,if_neg (not_not_intro err),if_pos discard]
    exact ⟨ret,.direct (prior.append written)⟩

theorem search_rule (o : Start l i book d code initial)
    (w : Inv l i book d code initial .search s)
    (guard : Guard initial s)
    (host : CandidateFind.X86_64.RequestEndHost code (searchGrant auth) (candidate_findCall initial.rip s)) :
    Total (Step c) (Audit auth c) .search s (Inv l i book d code initial .found) := by
  obtain ⟨parent,purpose,active,⟨r,data⟩,prior⟩ := w
  obtain ⟨path,called,arg⟩ := approach_search o parent guard
  rw [parent.sp] at path
  have before := data.keep called.setup.same
  have entry := search_entry o parent called arg before purpose active host
  obtain ⟨t,ys,run,_⟩ := (X86_64.discv5_candidate_find.equal.termination _ _ entry).1
  refine ⟨⟨_,t,.search path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | search alt length child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    obtain ⟨ret,result,next,stable⟩ :=
      search_post o parent called arg data purpose active entry child
    exact ⟨.search called arg ⟨r,before⟩ purpose active entry child,
      ret,result,purpose,active,⟨r,next⟩,prior.keep stable⟩

theorem advance_rule (o : Start l i book d code initial)
    (w : Inv l i book d code initial (.advance a) s)
    (guard : Guard initial s)
    (host : LookupAdvance.X86_64.SeedHost auth (c.advance a (lookup_advanceCall initial.rip s))) :
    Total (Step c) (Audit auth c) (.advance a) s (Inv l i book d code initial .leave) := by
  obtain ⟨parent,purpose,active,chosen,data,prior⟩ := w
  obtain ⟨path,called,arg⟩ := approach_launch o parent guard
  rw [parent.sp] at path
  have before := data.keep called.setup.same
  have entry := launch_entry o parent called arg before host
  obtain ⟨ys,t,run⟩ := entry.env.complete.1
  refine ⟨⟨_,t,.advance path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | advance alt length child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    refine ⟨.advance called arg before (prior.keep called.setup.same) chosen entry child,?_⟩
    rw [Inv,lookup_result purpose active chosen]
    exact launch_post parent called data prior entry child

end Discv5.RequestEnd.X86_64
