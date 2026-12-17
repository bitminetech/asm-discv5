import ImportedProofs.Discv5LookupStart.RISCV64Ending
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

theorem clear_rule (o : Start p base l i book d code initial)
    (w : Inv p base l i book d code initial (.found k) s) (guard : Guard p base initial s)
    (host : RequestStart.RISCV64.ClearMapping p (childPC base .zero) (zeroCall s base (lookupArea l k).base) (reserve l code)) :
    Total (Step c) (Audit c) (.clear k) s (Inv p base l i book d code initial (.cleared k)) := by
  obtain ⟨parent,pick,data,stable⟩ := w
  obtain ⟨path,called,arg⟩ := approach_zero o parent guard
  have entry := zero_entry o called arg host
  obtain ⟨t,ys,run,_⟩ := RISCV64.discv5_zero.equal.termination _ _ _ _ entry
  refine ⟨⟨_,t,.clear path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | clear alt length child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    exact ⟨.clear called arg entry child,zero_post o parent called data stable pick arg entry child⟩

theorem copy_rule (o : Start p base l i book d code initial)
    (w : Inv p base l i book d code initial (.cleared k) s) (guard : Guard p base initial s)
    (host : CopyMapping p (childPC base .copy) (copyCall s base (lookupArea l k).base (source initial)) (reserve l code)) :
    Total (Step c) (Audit c) (.copy k) s (Inv p base l i book d code initial (.copied k)) := by
  obtain ⟨parent,data,prior⟩ := w
  obtain ⟨path,called,arg⟩ := approach_copy o parent guard
  have sl := copy_slice o called arg
  have entry := copy_entry o called sl host
  obtain ⟨t,ys,run,_⟩ := (RISCV64.discv5_copy.equal.termination _ _ _ entry).1
  refine ⟨⟨_,t,.copy path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | copy alt length child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    exact ⟨.copy called arg entry child,copy_post o parent called data prior sl entry child⟩
end Discv5.LookupStart.RISCV64
