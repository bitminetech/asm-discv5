import ImportedProofs.Discv5RequestEnd.ARM64Launch
namespace Discv5.RequestEnd.ARM64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {feed : LookupAdvance.Input} {u : State} {c : LookupAdvance.ARM64.Driver l feed book d (borrow l code) u}

theorem launch_post {xs : List Store} {ys : List LookupAdvance.ARM64.Event} (parent : Located l code initial (lookupArea l feed.lookup).base (sitePC initial.pc 61) s)
    (call : Handoff l code s u (childPC initial.pc .lookup_advance) (sitePC initial.pc 64))
    (data : Launch l feed book d code s.mem)
    (frame : Writes l initial.mem s.mem xs)
    (entry : LookupAdvance.ARM64.Boundary c) (run : LookupAdvance.ARM64.Execution c ys t) :
    Pinned l code initial (sitePC initial.pc 64) t ∧ Outcome l book d code initial.mem t.mem ⟨xs,some feed⟩ := by
  have value := (ARM64.discv5_lookup_advance.equal.reference l feed book d (borrow l code) u c entry _ _ run).1
  have abi := ARM64.discv5_lookup_advance.equal.abi l feed book d (borrow l code) u c entry _ _ run
  have text := (entry.env.complete.2 _ _ run).2.2.2
  exact ⟨(call.resume abi text).pins parent.toPinned,
    .advanced (frame.keep call.setup.same) (data.keep call.setup.same) value⟩

end Discv5.RequestEnd.ARM64
