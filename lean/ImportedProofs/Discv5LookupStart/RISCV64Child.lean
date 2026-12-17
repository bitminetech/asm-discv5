import ImportedProofs.Discv5LookupStart.RISCV64Permit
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

variable {c : Driver p base l i book d code initial}

inductive ChildSafety (c : Driver p base l i book d code initial) :
    LookupStart.Op → Machine → Event → Machine → Prop where
  | body {s t part} (restore : part = .leave → (ramView p t) = (ramView p s)) : ChildSafety c (.body part) s (.body (localTrace base initial l part)) t
  | done {s u t ys}
      (called : Handoff p l code s u (childPC base .emit_done) (sitePC base 30))
      (args : DoneArgs l initial u)
      (facts : QueueData p l i initial u)
      (entry : EmitDone.RISCV64.Entry p i.capacity u (childPC base .emit_done))
      (run : EmitDone.RISCV64.Completed (childPC base .emit_done) u t ys)
      (grants : EmitDone.RISCV64.TraceGrants p u (childPC base .emit_done) ys) :
      ChildSafety c .done s (.done (emit_doneEvents base) ys) t
  | clear {s u t k ys}
      (called : Handoff p l code s u (childPC base .zero) (sitePC base 34))
      (args : ZeroArgs l k u)
      (entry : Zero.RISCV64.Entry (MsgFinish.RISCV64.headerLayout p) p.ordinary (childPC base .zero) u)
      (run : Zero.RISCV64.Completed (childPC base .zero) u t ys)
      (grants : ∀ e ∈ ys, Zero.RISCV64.Granted (MsgFinish.RISCV64.headerLayout p) (childPC base .zero) u e) :
      ChildSafety c (.clear k) s (.clear (zeroEvents base) ys) t
  | copy {s u t k ys}
      (called : Handoff p l code s u (childPC base .copy) (sitePC base 38))
      (args : CopyArgs l k initial u)
      (entry : Copy.RISCV64.Entry (MsgFinish.RISCV64.layout p) (childPC base .copy) u)
      (run : Copy.RISCV64.Call (childPC base .copy) u t ys)
      (grants : (∀ e ∈ ys, ∀ g ∈ e.granules, Span (Copy.RISCV64.codeRegion (childPC base .copy)) g.1 g.2 ∧
        ∀ j, j < g.2 → (MsgFinish.RISCV64.layout p).executable (g.1 + BitVec.ofNat 64 j)) ∧
        (∀ q ∈ ys.filterMap Copy.RISCV64.Access.read, (Copy.RISCV64.input u).Contains q ∧
          (MsgFinish.RISCV64.layout p).readable q) ∧
        (∀ q ∈ ys.filterMap Copy.RISCV64.Access.write, (Copy.RISCV64.output u).Contains q ∧
          (MsgFinish.RISCV64.layout p).writable q)) :
      ChildSafety c (.copy k) s (.copy (copyEvents base) ys) t
  | insert {s u t k n ys}
      (called : Handoff p l code s u (childPC base .candidate_insert) (sitePC base 52))
      (args : InsertArgs l k n u)
      (small : n < NodeFind.slotCount) (hit : (i.nodes n).marker = 1)
      (loans : Loans p l k n u)
      (data : Scanned l i book d (reserve l code) k n (ramView p u))
      (entry : CandidateInsert.RISCV64.Entry p u (childPC base .candidate_insert))
      (run : CandidateInsert.RISCV64.Completed (childPC base .candidate_insert) u t ys)
      (grants : ∀ e ∈ ys, CandidateInsert.RISCV64.Granted p u (childPC base .candidate_insert) e) :
      ChildSafety c (.insert k n) s (.insert (candidate_insertEvents base) ys) t
  | advance {s u t k ys}
      (called : Handoff p l code s u (childPC base .lookup_advance) (sitePC base 58))
      (args : LaunchArgs l k u)
      (data : Scanned l i book d (reserve l code) k NodeFind.slotCount (ramView p u))
      (change : Mutation l (lookupArea l k) (ramView p initial) (ramView p u))
      (entry : LookupAdvance.RISCV64.Boundary (c.advance k u))
      (run : LookupAdvance.RISCV64.Execution (c.advance k u) ys t)
      (grants : LookupAdvance.RISCV64.RaceFree (c.advance k u) ys t)
      (effects : LookupAdvance.RISCV64.Settlement (c.advance k u) ys t) :
      ChildSafety c (.advance k) s (.advance (lookup_advanceEvents base) ys) t

theorem children {op event} (one : Audit c op s event t) :
    ChildSafety c op s event t := by
  cases one with
  | body restore => exact .body restore
  | done call arg facts entry run =>
    have safe := RISCV64.discv5_emit_done.equal.memorySafety _ _ _ _ _ _ entry run
    exact .done call arg facts entry run safe.1
  | clear call arg entry run =>
    have safe := RISCV64.discv5_zero.equal.memorySafety _ _ _ _ _ _ entry run
    exact .clear call arg entry run safe.1
  | copy call arg entry run =>
    have safe := RISCV64.discv5_copy.equal.memorySafety _ _ _ _ _ entry run
    exact .copy call arg entry run ⟨safe.1,safe.2.1,safe.2.2.1⟩
  | insert call arg small hit loans data entry run =>
    have safe := RISCV64.discv5_candidate_insert.equal.memorySafety _ _ _ _ _ entry run
    exact .insert call arg small hit loans data entry run safe.1
  | @advance _ u _ k ys call arg data change entry run =>
    have race := RISCV64.discv5_lookup_advance.equal.concurrency
      p (childPC base .lookup_advance) l _ _ d (borrow l code) u (c.advance k u) entry ys t run
    have effects := RISCV64.discv5_lookup_advance.equal.effects
      p (childPC base .lookup_advance) l _ _ d (borrow l code) u (c.advance k u) entry ys t run
    exact .advance call arg data change entry run race effects
end Discv5.LookupStart.RISCV64
