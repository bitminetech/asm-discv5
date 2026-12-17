import ImportedProofs.Discv5LookupStart.Trail
import ImportedProofs.Discv5LookupStart.ARM64Copy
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

theorem zero_post {xs} {u : State} (o : Start l i book d code initial)
    (parent : Selected l code initial k (sitePC initial.pc 26) s) (call : Handoff l code s u (childPC initial.pc .zero) (sitePC initial.pc 29))
    (data : Before l i book d code (source initial) s.mem)
    (stable : LookupAdvance.Unchanged l initial.mem s.mem) (pick : vacant i = some k)
    (arg : ZeroArgs l k u)
    (en : Zero.ARM64.Entry u) (run : Zero.ARM64.Completed u t xs) :
    Selected l code initial k (sitePC initial.pc 29) t ∧
      Prepared l i book d code k (source initial) t.mem ∧
      Mutation l (lookupArea l k) initial.mem t.mem := by
  obtain ⟨clear,stableBytes⟩ := zero_write o arg en run
  obtain ⟨change,text⟩ := Setup.trail o.space (lookup_inside o.space.valid k) call.setup stableBytes
  have saved := call.resume (zero_return en run) text
  have keep := fun a b => (text a b).trans (call.setup a (.inl b))
  exact ⟨saved.select parent,data.clear pick o.input clear change (fun q h => keep q (.inl h)),
    fun q b miss => (change q b miss).trans (stable q b)⟩

theorem copy_post {xs} {u : State} (o : Start l i book d code initial)
    (parent : Selected l code initial k (sitePC initial.pc 29) s) (call : Handoff l code s u (childPC initial.pc .copy) (sitePC initial.pc 33))
    (data : Prepared l i book d code k (source initial) s.mem)
    (prior : Mutation l (lookupArea l k) initial.mem s.mem)
    (sl : Slice l (lookupArea l k).base (source initial) 32 u)
    (en : Copy.ARM64.Entry u) (run : Copy.ARM64.Completed u t xs) :
    Selected l code initial k (sitePC initial.pc 33) t ∧
      Prepared l i book d code k (lookupArea l k).base t.mem ∧
      Mutation l (lookupArea l k) initial.mem t.mem := by
  have copied := copy_effect o sl en run
  obtain ⟨change,text⟩ := Setup.trail o.space (copy_transfer o k).output call.setup copied.stable
  have saved := call.resume (copy_return en run) text
  exact ⟨saved.select parent,data.copy (fun j hj => (copied.byte j hj).trans
    (call.setup.read o.input j hj)) change,prior.slide change (prefix_inside o.space.valid k)⟩

end Discv5.LookupStart.ARM64
