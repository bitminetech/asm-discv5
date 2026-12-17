import ImportedProofs.Discv5LookupStart.ARM64Invariant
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

inductive Audit (c : Driver l i book d code initial) :
    LookupStart.Op → State → Event → State → Prop where
  | body {s t part} (restore : part = .leave → t.mem = s.mem) : Audit c (.body part) s (.body (localTrace initial l part)) t
  | done {s u t ys}
      (called : Handoff l code s u (childPC initial.pc .emit_done) (sitePC initial.pc 25))
      (args : DoneArgs l initial u)
      (facts : QueueData l i initial u)
      (entry : EmitDone.ARM64.Entry i.capacity u)
      (run : EmitDone.ARM64.Completed u t ys) :
      Audit c .done s (.done (emit_doneEvents initial.pc) ys) t
  | clear {s u t k ys}
      (called : Handoff l code s u (childPC initial.pc .zero) (sitePC initial.pc 29))
      (args : ZeroArgs l k u)
      (entry : Zero.ARM64.Entry u)
      (run : Zero.ARM64.Completed u t ys) :
      Audit c (.clear k) s (.clear (zeroEvents initial.pc) ys) t
  | copy {s u t k ys}
      (called : Handoff l code s u (childPC initial.pc .copy) (sitePC initial.pc 33))
      (args : CopyArgs l k initial u)
      (entry : Copy.ARM64.Entry u)
      (run : Copy.ARM64.Completed u t ys) :
      Audit c (.copy k) s (.copy (copyEvents initial.pc) ys) t
  | insert {s u t k n ys}
      (called : Handoff l code s u (childPC initial.pc .candidate_insert) (sitePC initial.pc 45))
      (args : InsertArgs l k n u)
      (small : n < NodeFind.slotCount) (hit : (i.nodes n).marker = 1)
      (loans : Loans l k n u)
      (data : Scanned l i book d (reserve l code) k n u.mem)
      (entry : CandidateInsert.ARM64.Entry u)
      (run : CandidateInsert.ARM64.Completed u t ys) :
      Audit c (.insert k n) s (.insert (candidate_insertEvents initial.pc) ys) t
  | advance {s u t k ys}
      (called : Handoff l code s u (childPC initial.pc .lookup_advance) (sitePC initial.pc 51))
      (args : LaunchArgs l k u)
      (data : Scanned l i book d (reserve l code) k NodeFind.slotCount u.mem)
      (change : Mutation l (lookupArea l k) initial.mem u.mem)
      (entry : LookupAdvance.ARM64.Boundary (c.advance k u))
      (run : LookupAdvance.ARM64.Execution (c.advance k u) ys t) :
      Audit c (.advance k) s (.advance (lookup_advanceEvents initial.pc) ys) t

variable {c : Driver l i book d code initial}

theorem local_step {part : Local} {post : State → Prop}
    (path : Replay initial.pc (continuation initial) s (localTrace initial l part) t)
    (restore : part = .leave → t.mem = s.mem)
    (done : post t) :
    Total (Step c) (Audit c) (.body part) s post := by
  refine Total.single (Step.body path rfl) ?_ (.body restore) done
  intro e u other
  cases other with
  | body alt length =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    exact ⟨rfl,rfl⟩

end Discv5.LookupStart.ARM64
