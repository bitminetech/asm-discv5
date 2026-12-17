import ImportedProofs.Discv5LookupStart.X86_64Ending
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

theorem clear_rule (o : Start l i book d code initial)
    (w : Inv l i book d code initial (.found k) s) (guard : Guard initial s)
    (host : RequestStart.X86_64.ClearMapping auth (zeroCall initial.rip s) (reserve l code)) :
    Total (Step c) (Audit auth c) (.clear k) s (Inv l i book d code initial (.cleared k)) := by
  obtain ⟨parent,pick,data,stable⟩ := w
  obtain ⟨path,called,arg⟩ := approach_zero o parent guard
  rw [parent.sp] at path
  have entry := zero_entry o parent called arg host
  obtain ⟨t,ys,run,_⟩ := (X86_64.discv5_zero.equal.termination _ _ entry).1
  refine ⟨⟨_,t,.clear path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | clear alt length child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    exact ⟨.clear called arg entry child,zero_post o parent called data stable pick arg entry child⟩

theorem copy_rule (o : Start l i book d code initial)
    (w : Inv l i book d code initial (.cleared k) s) (guard : Guard initial s)
    (host : CopyMapping auth (copyCall initial.rip s) (reserve l code)) :
    Total (Step c) (Audit auth c) (.copy k) s (Inv l i book d code initial (.copied k)) := by
  obtain ⟨parent,data,prior⟩ := w
  obtain ⟨path,called,arg⟩ := approach_copy o parent guard
  rw [parent.sp] at path
  have sl := copy_slice o parent called arg
  have entry := copy_entry o sl host
  obtain ⟨t,ys,run,_⟩ := (X86_64.discv5_copy.equal.termination _ _ entry).1
  refine ⟨⟨_,t,.copy path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | copy alt length child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    exact ⟨.copy called arg entry child,copy_post o parent called data prior sl entry child⟩
end Discv5.LookupStart.X86_64
