import ImportedProofs.Discv5LookupStart.Result
import ImportedProofs.Discv5LookupStart.ARM64Launch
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

variable {u : State} {c : LookupAdvance.ARM64.Driver l (lookup i k) (recipients i book d) d (borrow l code) u}

theorem launch_post {ys : List LookupAdvance.ARM64.Event} (parent : Selected l code initial k (sitePC initial.pc 48) s)
    (call : Handoff l code s u (childPC initial.pc .lookup_advance) (sitePC initial.pc 51))
    (data : Scanned l i book d (reserve l code) k NodeFind.slotCount s.mem)
    (frame : Mutation l (lookupArea l k) initial.mem s.mem)
    (entry : LookupAdvance.ARM64.Boundary c) (run : LookupAdvance.ARM64.Execution c ys t) :
    Pinned l code initial (sitePC initial.pc 51) t ∧ Outcome l i book d code initial.mem t.mem (reference i) := by
  have value := (ARM64.discv5_lookup_advance.equal.reference l (lookup i k) (recipients i book d) d (borrow l code) u c entry _ _ run).1
  have abi := ARM64.discv5_lookup_advance.equal.abi l (lookup i k) (recipients i book d) d (borrow l code) u c entry _ _ run
  have text := (entry.env.complete.2 _ _ run).2.2.2
  have change : Mutation l (lookupArea l k) initial.mem u.mem :=
    fun q hit miss => (call.setup.same q hit).trans (frame q hit miss)
  rw [reference,data.hit]
  exact ⟨(call.resume abi text).pins parent.toPinned,.started change (call.setup.scanned data) value⟩

end Discv5.LookupStart.ARM64
