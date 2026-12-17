import ImportedProofs.Discv5LookupStart.X86_64Activation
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

theorem full_rule (o : Start l i book d code initial) (w : Inv l i book d code initial .finish s)
    (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .full) s (Inv l i book d code initial .leave) := by
  obtain ⟨h,out⟩ := w
  have path := (full_exit o.entry (h.cursor o guard) (o.valid 45)).1
  exact local_step path (by intro h; cases h) ⟨⟨rfl,h.sp,h.work,h.fixed,h.live,h.frame,h.target⟩,out⟩

theorem leave_rule (o : Start l i book d code initial) (w : Inv l i book d code initial .leave s)
    (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .leave) s (Inv l i book d code initial .done) := by
  obtain ⟨h,out⟩ := w
  obtain ⟨t,path,same,ret,_⟩ := leave o h guard
  apply local_step path (fun _ => by rw [same])
  simp only [Inv,same]
  exact ⟨ret,out,h.text o⟩
end Discv5.LookupStart.X86_64
