import ImportedProofs.Discv5LookupStart.X86_64Permit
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

inductive ChildSafety (auth : MsgFinish.X86_64.Authority) (c : Driver l i book d code initial) :
    LookupStart.Op → Cpu → Event → Cpu → Prop where
  | body {s t part} (restore : part = .leave → (byteView t.mem) = (byteView s.mem)) : ChildSafety auth c (.body part) s (.body (localTrace initial l part)) t
  | done {s u t ys}
      (called : Handoff l code s u (childPC initial.rip .emit_done) (sitePC initial.rip 21))
      (args : DoneArgs l initial u)
      (facts : QueueData l i initial u)
      (entry : EmitDone.X86_64.Entry (LookupAdvance.X86_64.doneGrant auth) i.capacity u)
      (run : EmitDone.X86_64.Completed u t ys)
      (grants : LookupAdvance.X86_64.PublicationGrants (LookupAdvance.X86_64.doneGrant auth) u t ys) :
      ChildSafety auth c .done s (.done (emit_doneEvents initial.rip (top l)) ys) t
  | clear {s u t k ys}
      (called : Handoff l code s u (childPC initial.rip .zero) (sitePC initial.rip 25))
      (args : ZeroArgs l k u)
      (entry : Zero.X86_64.Entry (RequestStart.X86_64.zeroAuthority auth) u)
      (run : Zero.X86_64.Completed u t ys)
      (grants : ∀ e ∈ ys, Zero.X86_64.Granted (RequestStart.X86_64.zeroAuthority auth) u e) :
      ChildSafety auth c (.clear k) s (.clear (zeroEvents initial.rip (top l)) ys) t
  | copy {s u t k ys}
      (called : Handoff l code s u (childPC initial.rip .copy) (sitePC initial.rip 29))
      (args : CopyArgs l k initial u)
      (entry : Copy.X86_64.Entry (copyAuthority auth) u)
      (run : Copy.X86_64.Completed u t ys)
      (grants : ∀ e ∈ ys, Copy.X86_64.Granted (copyAuthority auth) u e) :
      ChildSafety auth c (.copy k) s (.copy (copyEvents initial.rip (top l)) ys) t
  | insert {s u t k n ys}
      (called : Handoff l code s u (childPC initial.rip .candidate_insert) (sitePC initial.rip 39))
      (args : InsertArgs l k n u)
      (small : n < NodeFind.slotCount) (hit : (i.nodes n).marker = 1)
      (loans : Loans l k n u)
      (data : Scanned l i book d (reserve l code) k n (byteView u.mem))
      (entry : CandidateInsert.X86_64.Entry (insertGrant auth) u)
      (run : CandidateInsert.X86_64.Completed u t ys)
      (grants : ∀ e ∈ ys, CandidateInsert.X86_64.EventGranted (insertGrant auth) u e) :
      ChildSafety auth c (.insert k n) s (.insert (candidate_insertEvents initial.rip (top l)) ys) t
  | advance {s u t k ys}
      (called : Handoff l code s u (childPC initial.rip .lookup_advance) (sitePC initial.rip 45))
      (args : LaunchArgs l k u)
      (data : Scanned l i book d (reserve l code) k NodeFind.slotCount (byteView u.mem))
      (change : Mutation l (lookupArea l k) (byteView initial.mem) (byteView u.mem))
      (entry : LookupAdvance.X86_64.Boundary auth (c.advance k u))
      (run : LookupAdvance.X86_64.Execution (c.advance k u) ys t)
      (grants : LookupAdvance.X86_64.RaceFree auth (c.advance k u) ys t)
      (effects : LookupAdvance.X86_64.Settlement auth (c.advance k u) ys t) :
      ChildSafety auth c (.advance k) s (.advance (lookup_advanceEvents initial.rip (top l)) ys) t

theorem children {op event} (one : Audit auth c op s event t) :
    ChildSafety auth c op s event t := by
  cases one with
  | body restore => exact .body restore
  | done call arg facts entry run =>
    have safe := X86_64.discv5_emit_done.equal.memorySafety _ _ _ _ _ entry run
    exact .done call arg facts entry run safe
  | clear call arg entry run =>
    have safe := X86_64.discv5_zero.equal.memorySafety _ _ _ _ entry run
    exact .clear call arg entry run safe.1
  | copy call arg entry run =>
    have safe := X86_64.discv5_copy.equal.memorySafety _ _ _ _ entry run
    exact .copy call arg entry run safe.1
  | insert call arg small hit loans data entry run =>
    have safe := X86_64.discv5_candidate_insert.equal.memorySafety _ _ _ _ entry run
    exact .insert call arg small hit loans data entry run safe.1
  | @advance _ u _ k ys call arg data change entry run =>
    have race := X86_64.discv5_lookup_advance.equal.concurrency
      l _ _ d (borrow l code) u auth (c.advance k u) entry ys t run
    have effects := X86_64.discv5_lookup_advance.equal.effects
      l _ _ d (borrow l code) u auth (c.advance k u) entry ys t run
    exact .advance call arg data change entry run race effects
end Discv5.LookupStart.X86_64
