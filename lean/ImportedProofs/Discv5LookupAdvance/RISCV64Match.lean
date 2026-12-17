import ImportedProofs.Discv5LookupAdvance.RISCV64Comparable
noncomputable section

namespace Discv5.LookupAdvance.RISCV64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {c : Driver p base l i peers d code initial}

variable {peers' : Peers} {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l i peers' d' code other}

theorem request_public (same : Comparable c c') {pos trial prior}
    (mem : (.request pos trial prior) ∈ route i)
      (h : Handoff p l code s u (childPC base .request_start) (sitePC base 61))
      (first : RequestStart.vacant l (ramView p u) = trial.allocated.map Fin.val)
      (current : Current l (ramView p u) (feed l i peers (ramView p initial) d prior))
      (h' : Handoff p l code s' u' (childPC base .request_start) (sitePC base 61))
      (first' : RequestStart.vacant l (ramView p u') = trial.allocated.map Fin.val)
      (current' : Current l (ramView p u') (feed l i peers' (ramView p other) d' prior)) :
    RequestStart.RISCV64.Comparable (base := (childPC base .request_start)) (c.request pos trial prior u) (c'.request pos trial prior u') := by
  refine ⟨(by rw [stackPointer,stackPointer,h.sp,h'.sp]),first.trans first'.symm,?_,?_⟩
  · intro j hit
    have chosen := selected_slot first (.inl hit)
    have seq := (same.choices _ _ _ mem j chosen).1
    simp only [RequestStart.message,RequestStart.Args.message,current.2,current'.2,seq,and_self]
  · intro j hit
    have chosen := selected_slot first (.inr hit)
    obtain ⟨_,choice,links⟩ := same.choices _ _ _ mem j chosen
    refine ⟨?_,links u u'⟩
    rw [planned_packet current,planned_packet current']
    exact choice

end Discv5.LookupAdvance.RISCV64
