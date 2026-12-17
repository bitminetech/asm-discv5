import ImportedProofs.Discv5LookupStart.X86_64Ending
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

variable {c : Driver l i book d code initial}

theorem insert_rule (o : Start l i book d code initial) (small : n < NodeFind.slotCount)
    (hit : (i.nodes n).marker = 1)
    (w : Inv l i book d code initial (.insert k n) s) (guard : Guard initial s)
    (host : InsertMapping (insertGrant auth) (candidate_insertCall initial.rip s) code) :
    Total (Step c) (Audit auth c) (.insert k n) s (Inv l i book d code initial (.next k n)) := by
  obtain ⟨parent,data,prior⟩ := w
  obtain ⟨path,called,arg⟩ := approach_insert o parent guard
  rw [parent.sp] at path
  have before := called.setup.scanned data
  have loans := arg.loans before
  have entry := insert_entry o parent called loans small host
  obtain ⟨t,ys,run,_⟩ := (X86_64.discv5_candidate_insert.equal.termination _ _ entry).1
  refine ⟨⟨_,t,.insert path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | insert alt length child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    obtain ⟨ret,progress⟩ := insert_post o parent called data small hit arg entry child
    have change := (insert_frame o called loans entry child).1
    refine ⟨.insert called arg small hit loans before entry child,ret,progress,?_⟩
    apply prior.slide _ (updates_inside o.space.valid k)
    exact fun q b miss => (change q b miss).trans (called.setup.same q b)

theorem launch_rule (o : Start l i book d code initial)
    (w : Inv l i book d code initial (.scan k NodeFind.slotCount) s) (guard : Guard initial s)
    (host : LookupAdvance.X86_64.SeedHost auth (c.advance k (lookup_advanceCall initial.rip s))) :
    Total (Step c) (Audit auth c) (.advance k) s (Inv l i book d code initial .leave) := by
  obtain ⟨parent,data,prior⟩ := w
  obtain ⟨path,called,arg⟩ := approach_launch o parent.toSelected guard
  rw [parent.sp] at path
  have before := called.setup.scanned data
  have entry := launch_entry o parent.toSelected called arg before host
  obtain ⟨ys,t,run⟩ := entry.env.complete.1
  refine ⟨⟨_,t,.advance path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | advance alt length child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    exact ⟨.advance called arg before
        (fun q b miss => (called.setup.same q b).trans (prior q b miss)) entry child,
      launch_post parent.toSelected called data prior entry child⟩
end Discv5.LookupStart.X86_64
