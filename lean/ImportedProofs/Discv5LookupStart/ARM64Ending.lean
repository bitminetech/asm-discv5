import ImportedProofs.Discv5LookupStart.ARM64Activation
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

theorem full_rule (o : Start l i book d code initial) (w : Inv l i book d code initial .finish s)
    (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .full) s (Inv l i book d code initial .leave) := by
  obtain ⟨h,out⟩ := w
  have path := (full_exit o.entry (h.cursor o guard)).1
  exact local_step path (by intro h; cases h) ⟨⟨rfl,h.sp,h.work,h.fixed,h.live,h.frame,h.target⟩,out⟩

theorem leave_rule (o : Start l i book d code initial) (w : Inv l i book d code initial .leave s)
    (guard : Guard initial s)
    (read : ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true) :
    Total (Step c) (Audit c) (.body .leave) s (Inv l i book d code initial .done) := by
  obtain ⟨h,out⟩ := w
  obtain ⟨t,path,same,ret,_⟩ := leave o h guard read
  apply local_step path (fun _ => by rw [same])
  simp only [Inv,same]
  exact ⟨ret,out,h.text o⟩
end Discv5.LookupStart.ARM64
