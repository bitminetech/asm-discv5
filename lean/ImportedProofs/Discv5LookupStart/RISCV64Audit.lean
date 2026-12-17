import ImportedProofs.Discv5LookupStart.RISCV64Invariant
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

inductive Audit (c : Driver p base l i book d code initial) :
    LookupStart.Op → Machine → Event → Machine → Prop where
  | body {s t part} (restore : part = .leave → (ramView p t) = (ramView p s)) : Audit c (.body part) s (.body (localTrace base initial l part)) t
  | done {s u t ys}
      (called : Handoff p l code s u (childPC base .emit_done) (sitePC base 30))
      (args : DoneArgs l initial u)
      (facts : QueueData p l i initial u)
      (entry : EmitDone.RISCV64.Entry p i.capacity u (childPC base .emit_done))
      (run : EmitDone.RISCV64.Completed (childPC base .emit_done) u t ys) :
      Audit c .done s (.done (emit_doneEvents base) ys) t
  | clear {s u t k ys}
      (called : Handoff p l code s u (childPC base .zero) (sitePC base 34))
      (args : ZeroArgs l k u)
      (entry : Zero.RISCV64.Entry (MsgFinish.RISCV64.headerLayout p) p.ordinary (childPC base .zero) u)
      (run : Zero.RISCV64.Completed (childPC base .zero) u t ys) :
      Audit c (.clear k) s (.clear (zeroEvents base) ys) t
  | copy {s u t k ys}
      (called : Handoff p l code s u (childPC base .copy) (sitePC base 38))
      (args : CopyArgs l k initial u)
      (entry : Copy.RISCV64.Entry (MsgFinish.RISCV64.layout p) (childPC base .copy) u)
      (run : Copy.RISCV64.Call (childPC base .copy) u t ys) :
      Audit c (.copy k) s (.copy (copyEvents base) ys) t
  | insert {s u t k n ys}
      (called : Handoff p l code s u (childPC base .candidate_insert) (sitePC base 52))
      (args : InsertArgs l k n u)
      (small : n < NodeFind.slotCount) (hit : (i.nodes n).marker = 1)
      (loans : Loans p l k n u)
      (data : Scanned l i book d (reserve l code) k n (ramView p u))
      (entry : CandidateInsert.RISCV64.Entry p u (childPC base .candidate_insert))
      (run : CandidateInsert.RISCV64.Completed (childPC base .candidate_insert) u t ys) :
      Audit c (.insert k n) s (.insert (candidate_insertEvents base) ys) t
  | advance {s u t k ys}
      (called : Handoff p l code s u (childPC base .lookup_advance) (sitePC base 58))
      (args : LaunchArgs l k u)
      (data : Scanned l i book d (reserve l code) k NodeFind.slotCount (ramView p u))
      (change : Mutation l (lookupArea l k) (ramView p initial) (ramView p u))
      (entry : LookupAdvance.RISCV64.Boundary (c.advance k u))
      (run : LookupAdvance.RISCV64.Execution (c.advance k u) ys t) :
      Audit c (.advance k) s (.advance (lookup_advanceEvents base) ys) t

variable {c : Driver p base l i book d code initial}

theorem local_step {part : Local} {post : Machine → Prop}
    (path : BodyReplay base (link initial) s (localTrace base initial l part) t)
    (restore : part = .leave → (ramView p t) = (ramView p s))
    (done : post t) :
    Total (Step c) (Audit c) (.body part) s post := by
  refine Total.single (Step.body path rfl) ?_ (.body restore) done
  intro e u other
  cases other with
  | body alt length =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    exact ⟨rfl,rfl⟩

end Discv5.LookupStart.RISCV64
