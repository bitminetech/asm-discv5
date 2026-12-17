import ImportedProofs.Discv5LookupStart.Trail
import ImportedProofs.Discv5LookupStart.RISCV64Copy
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

theorem zero_post {xs} {u : Machine} (o : Start p base l i book d code initial)
    (parent : Selected p base l code initial k (sitePC base 31) s) (call : Handoff p l code s u (childPC base .zero) (sitePC base 34))
    (data : Before l i book d code (source initial) (ramView p s))
    (stable : LookupAdvance.Unchanged l (ramView p initial) (ramView p s)) (pick : vacant i = some k)
    (arg : ZeroArgs l k u)
    (en : Zero.RISCV64.Entry (MsgFinish.RISCV64.headerLayout p) p.ordinary (childPC base .zero) u) (run : Zero.RISCV64.Completed (childPC base .zero) u t xs) :
    Selected p base l code initial k (sitePC base 34) t ∧
      Prepared l i book d code k (source initial) (ramView p t) ∧
      Mutation l (lookupArea l k) (ramView p initial) (ramView p t) := by
  obtain ⟨clear,stableBytes⟩ := zero_write o arg en run
  obtain ⟨change,text⟩ := Setup.trail o.space (lookup_inside o.space.valid k) call.setup stableBytes
  have saved := call.resume (zero_return en run) text
  have keep := fun a b => (text a b).trans (call.setup a (.inl b))
  exact ⟨saved.select parent,data.clear pick o.input clear change (fun q h => keep q (.inl h)),
    fun q b miss => (change q b miss).trans (stable q b)⟩

theorem copy_post {xs} {u : Machine} (o : Start p base l i book d code initial)
    (parent : Selected p base l code initial k (sitePC base 34) s) (call : Handoff p l code s u (childPC base .copy) (sitePC base 38))
    (data : Prepared l i book d code k (source initial) (ramView p s))
    (prior : Mutation l (lookupArea l k) (ramView p initial) (ramView p s))
    (sl : Slice l (lookupArea l k).base (source initial) 32 u)
    (en : Copy.RISCV64.Entry (MsgFinish.RISCV64.layout p) (childPC base .copy) u) (run : Copy.RISCV64.Call (childPC base .copy) u t xs) :
    Selected p base l code initial k (sitePC base 38) t ∧
      Prepared l i book d code k (lookupArea l k).base (ramView p t) ∧
      Mutation l (lookupArea l k) (ramView p initial) (ramView p t) := by
  have copied := copy_effect o sl en run
  obtain ⟨change,text⟩ := Setup.trail o.space (copy_transfer o k).output call.setup copied.stable
  have saved := call.resume (copy_return en run) text
  exact ⟨saved.select parent,data.copy (fun j hj => (copied.byte j hj).trans
    (call.setup.read o.input j hj)) change,prior.slide change (prefix_inside o.space.valid k)⟩

end Discv5.LookupStart.RISCV64
