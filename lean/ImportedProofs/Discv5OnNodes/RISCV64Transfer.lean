import ImportedProofs.Discv5OnNodes.ScanDisclosure
import ImportedProofs.Discv5OnNodes.RISCV64LK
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

variable {r : Input} {peers' : Peers} {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l r peers' d' code other}

theorem scan_request (same : ScanPublic c c') {pos trial prior trial' prior'}
    (mem : (.request pos trial prior) ∈ route i)
    (mem' : (.request pos trial' prior') ∈ route r)
    (kind : trial.kind = trial'.kind) (count : trial.count = trial'.count)
    (dist : trial.distances = trial'.distances) (pick : trial.allocated = trial'.allocated)
      (h : Handoff p l code s u (childPC base .request_start) (sitePC base 61))
      (first : RequestStart.vacant l (ramView p u) = trial.allocated.map Fin.val)
      (current : Current l (ramView p u) (feed l i peers (ramView p initial) d prior))
      (h' : Handoff p l code s' u' (childPC base .request_start) (sitePC base 61))
      (first' : RequestStart.vacant l (ramView p u') = trial'.allocated.map Fin.val)
      (current' : Current l (ramView p u') (feed l r peers' (ramView p other) d' prior'))
    {ys ys' : List RequestStart.RISCV64.Event}
    (en : RequestStart.RISCV64.Boundary (c.request pos trial prior u)) (en' : RequestStart.RISCV64.Boundary (c'.request pos trial' prior' u'))
    (run : RequestStart.RISCV64.Execution (c.request pos trial prior u) ys t) (run' : RequestStart.RISCV64.Execution (c'.request pos trial' prior' u') ys' t') :
    ys = ys' ∧ RequestStart.Releases l (loan l code)
      (deliveries l i peers (ramView p initial) d pos trial prior)
      (deliveries l r peers' (ramView p other) d' pos trial' prior') (ramView p u) (ramView p u') (ramView p t) (ramView p t') := by
  have args : requestArgs l i pos trial = requestArgs l r pos trial' := by
    rw [requestArgs,requestArgs,same.keys.slot,kind,count,dist]
  have original := first'
  rw [← pick] at first'
  have inputs := same.choices _ _ _ mem _ _ mem' kind count dist pick
  have transfer (arg : RequestStart.Args) (eq : requestArgs l i pos trial = arg)
      (right : RequestStart.RISCV64.Driver p (childPC base .request_start) l (recipient l r peers' (ramView p other) d' prior' pos) arg (loan l code) u')
      (ready : RequestStart.RISCV64.Boundary right) (done : RequestStart.RISCV64.Execution right ys' t')
      (binds : ∀ j, trial.allocated = some j → ((c.request pos trial prior u) j).bind = (right j).bind) :
      ys = ys' ∧ RequestStart.Releases l (loan l code)
        (RequestStart.deliveries l (ramView p u) (requestArgs l i pos trial) (recipient l i peers (ramView p initial) d prior pos))
        (RequestStart.deliveries l (ramView p u') arg (recipient l r peers' (ramView p other) d' prior' pos))
        (ramView p u) (ramView p u') (ramView p t) (ramView p t') := by
    subst arg
    have pub : RequestStart.RISCV64.Comparable (base := (childPC base .request_start)) (c.request pos trial prior u) right := by
      refine ⟨(by rw [stackPointer,stackPointer,h.sp,h'.sp]),first.trans first'.symm,?_,?_⟩
      · intro j hit
        have chosen := selected_slot first (.inl hit)
        have seq := (inputs j chosen).1
        simp only [RequestStart.message,RequestStart.Args.message,current.2,current'.2,seq,and_self]
      · intro j hit
        have chosen := selected_slot first (.inr hit)
        refine ⟨?_,binds j chosen⟩
        rw [planned_packet current,args,planned_packet current']
        exact (inputs j chosen).2.1
    exact ⟨RISCV64.discv5_request_start.equal.publicTrace
          p (childPC base .request_start) l _ _ _ (loan l code) u u' (c.request pos trial prior u) right en ready pub _ _ _ _ run done,
      RISCV64.discv5_request_start.equal.disclosure
          p (childPC base .request_start) l _ _ _ (loan l code) u u' (c.request pos trial prior u) right en ready pub _ _ _ _ run done⟩
  have out := transfer _ args (c'.request pos trial' prior' u') en' run' (fun j hit => (inputs j hit).2.2 u u')
  rw [call_order first current,call_order original current'] at out
  exact out

end Discv5.LookupAdvance.RISCV64
