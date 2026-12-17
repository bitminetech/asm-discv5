import ImportedProofs.Discv5LookupStart.ARM64Ending
namespace Discv5.LookupStart.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver l i book d code initial}

theorem insert_rule (o : Start l i book d code initial) (small : n < NodeFind.slotCount)
    (hit : (i.nodes n).marker = 1)
    (w : Inv l i book d code initial (.insert k n) s) (guard : Guard initial s)
    (host : InsertMapping (candidate_insertCall initial.pc s) code) :
    Total (Step c) (Audit c) (.insert k n) s (Inv l i book d code initial (.next k n)) := by
  obtain ⟨parent,data,prior⟩ := w
  obtain ⟨path,called,arg⟩ := approach_insert o parent guard
  have before := called.setup.scanned data
  have loans := arg.loans before
  have entry := insert_entry o called loans small host
  obtain ⟨t,ys,run,_⟩ := ARM64.discv5_candidate_insert.equal.termination _ entry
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
    (host : LookupAdvance.ARM64.SeedHost (c.advance k (lookup_advanceCall initial.pc s))) :
    Total (Step c) (Audit c) (.advance k) s (Inv l i book d code initial .leave) := by
  obtain ⟨parent,data,prior⟩ := w
  obtain ⟨path,called,arg⟩ := approach_launch o parent.toSelected guard
  have before := called.setup.scanned data
  have entry := launch_entry o called arg before host
  obtain ⟨ys,t,run⟩ := entry.env.complete.1
  refine ⟨⟨_,t,.advance path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | advance alt length child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    exact ⟨.advance called arg before
        (fun q b miss => (called.setup.same q b).trans (prior q b miss)) entry child,
      launch_post parent.toSelected called data prior entry child⟩
end Discv5.LookupStart.ARM64
