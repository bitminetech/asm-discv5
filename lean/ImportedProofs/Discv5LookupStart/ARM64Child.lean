import ImportedProofs.Discv5LookupStart.ARM64Permit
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

inductive ChildSafety (c : Driver l i book d code initial) :
    LookupStart.Op → State → Event → State → Prop where
  | body {s t part} (restore : part = .leave → t.mem = s.mem) : ChildSafety c (.body part) s (.body (localTrace initial l part)) t
  | done {s u t ys}
      (called : Handoff l code s u (childPC initial.pc .emit_done) (sitePC initial.pc 25))
      (args : DoneArgs l initial u)
      (facts : QueueData l i initial u)
      (entry : EmitDone.ARM64.Entry i.capacity u)
      (run : EmitDone.ARM64.Completed u t ys)
      (grants : LookupAdvance.ARM64.PublicationGrants u t ys) :
      ChildSafety c .done s (.done (emit_doneEvents initial.pc) ys) t
  | clear {s u t k ys}
      (called : Handoff l code s u (childPC initial.pc .zero) (sitePC initial.pc 29))
      (args : ZeroArgs l k u)
      (entry : Zero.ARM64.Entry u)
      (run : Zero.ARM64.Completed u t ys)
      (grants : ∀ e ∈ ys, Zero.ARM64.Granted u e) :
      ChildSafety c (.clear k) s (.clear (zeroEvents initial.pc) ys) t
  | copy {s u t k ys}
      (called : Handoff l code s u (childPC initial.pc .copy) (sitePC initial.pc 33))
      (args : CopyArgs l k initial u)
      (entry : Copy.ARM64.Entry u)
      (run : Copy.ARM64.Completed u t ys)
      (grants : ∀ e ∈ ys, Copy.ARM64.Granted u e) :
      ChildSafety c (.copy k) s (.copy (copyEvents initial.pc) ys) t
  | insert {s u t k n ys}
      (called : Handoff l code s u (childPC initial.pc .candidate_insert) (sitePC initial.pc 45))
      (args : InsertArgs l k n u)
      (small : n < NodeFind.slotCount) (hit : (i.nodes n).marker = 1)
      (loans : Loans l k n u)
      (data : Scanned l i book d (reserve l code) k n u.mem)
      (entry : CandidateInsert.ARM64.Entry u)
      (run : CandidateInsert.ARM64.Completed u t ys)
      (grants : ∀ e ∈ ys, CandidateInsert.ARM64.Granted u e) :
      ChildSafety c (.insert k n) s (.insert (candidate_insertEvents initial.pc) ys) t
  | advance {s u t k ys}
      (called : Handoff l code s u (childPC initial.pc .lookup_advance) (sitePC initial.pc 51))
      (args : LaunchArgs l k u)
      (data : Scanned l i book d (reserve l code) k NodeFind.slotCount u.mem)
      (change : Mutation l (lookupArea l k) initial.mem u.mem)
      (entry : LookupAdvance.ARM64.Boundary (c.advance k u))
      (run : LookupAdvance.ARM64.Execution (c.advance k u) ys t)
      (grants : LookupAdvance.ARM64.RaceFree (c.advance k u) ys t)
      (effects : LookupAdvance.ARM64.Settlement (c.advance k u) ys t) :
      ChildSafety c (.advance k) s (.advance (lookup_advanceEvents initial.pc) ys) t

theorem children {op event} (one : Audit c op s event t) :
    ChildSafety c op s event t := by
  cases one with
  | body restore => exact .body restore
  | done call arg facts entry run =>
    have safe := ARM64.discv5_emit_done.equal.memorySafety _ _ _ _ entry run
    exact .done call arg facts entry run safe
  | clear call arg entry run =>
    have safe := ARM64.discv5_zero.equal.memorySafety _ _ _ entry run
    exact .clear call arg entry run safe.1
  | copy call arg entry run =>
    have safe := ARM64.discv5_copy.equal.memorySafety _ _ _ entry run
    exact .copy call arg entry run safe.1
  | insert call arg small hit loans data entry run =>
    have safe := ARM64.discv5_candidate_insert.equal.memorySafety _ _ _ entry run
    exact .insert call arg small hit loans data entry run safe.1
  | @advance _ u _ k ys call arg data change entry run =>
    have race := ARM64.discv5_lookup_advance.equal.concurrency
      l _ _ d (borrow l code) u (c.advance k u) entry ys t run
    have effects := ARM64.discv5_lookup_advance.equal.effects
      l _ _ d (borrow l code) u (c.advance k u) entry ys t run
    exact .advance call arg data change entry run race effects
end Discv5.LookupStart.ARM64
