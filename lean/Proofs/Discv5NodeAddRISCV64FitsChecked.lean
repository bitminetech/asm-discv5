import Proofs.Discv5NodeAddRISCV64FitsGrants
import Proofs.Discv5NodeAddRISCV64FitsResult
import Proofs.Discv5NodeAddRISCV64FitsBranch
import Proofs.Discv5NodeAddRISCV64Search

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

structure FitsCallTrace (p : Placement) (initial entered out : Machine) (base bucket excluded : Address)
    (trace : List Discv5.IPFits.RISCV64.Event) : Prop where
  loans : FitsLoans p initial entered
  ready : PreparedState p initial entered
  bucketReg : entered.regs.get? .x12 = some bucket
  excludedReg : entered.regs.get? .x13 = some excluded
  child : Discv5.IPFits.RISCV64.Entry p entered (childPC base .fits)
  done : Discv5.IPFits.RISCV64.Completed (childPC base .fits) entered out trace

theorem checked_fits_call {p : Placement} {s t : Machine} {base bucket excluded : Address} {offset : Nat}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (ready : PreparedState p s t)
    (accepted : (EndpointResult p s).1 ≠ 0)
    (pc : t.regs.get? .PC = some (childPC base .fits)) (ra : t.regs.get? .x1 = some (resumePC base offset))
    (context : t.regs.get? .x10 = some (scratchBase s))
    (candidate : t.regs.get? .x11 = some (endpointBuffer s).base)
    (label : t.regs.get? .x12 = some bucket) (exclude : t.regs.get? .x13 = some excluded)
    (call : offset = 108 ∨ offset = 142)
    (platform : Discv5.IPFits.RISCV64.Boundary p t (childPC base .fits)) :
    ∃ u trace result, Replay base (continuation s) t trace u ∧ PreparedState p s u ∧
      trace.length ≤ 95146 ∧ u.regs.get? .PC = some (resumePC base offset) ∧
      u.regs.get? .x10 = some result ∧
      (result != 0#64) = fits (tableView p s) (EndpointResult p s).2 bucket excluded ∧
      (∀ i < 13, savedGpr u i = savedGpr t i) ∧
      (FitsTraceEvidence → SafeReplay p s base t trace u ∧ PeerReplay p s base t trace u) ∧
      ∃ events, FitsCallTrace p s t u base bucket excluded events ∧ trace = events.map fitsAccess := by
  have loans := fits_loans entry ready.frame ready.stack context candidate
  have family := fits_family loans ready.endpoint accepted
  have policy := fits_policy entry ready.stackOnly loans
  have child := fits_entry entry ready.frame loans pc ready.stack ra context candidate label exclude
    family policy ready.present call platform
  have linked : childAtOffset offset = some .fits := by rcases call with rfl | rfl <;> rfl
  obtain ⟨u,trace,run,frame,bound,returned,sp,saved,value,outside,_,cert,events,completed,expected⟩ :=
    fits_run entry ready.frame child linked ra ready.stack (fits_grants entry loans)
  have rootOutside : StackFrame p s u := by
    intro physical denied
    apply (outside physical ?_).trans (ready.stackOnly physical denied)
    rintro ⟨a,inside,alias⟩
    exact denied ⟨a,fits_stack_in loans inside,alias.symm⟩
  have savedImage := saved_after_nested_stack entry loans.stack ready.saved outside
  have present : SavedPresence u := fun i fit => by rw [saved i fit]; exact ready.present i fit
  have endpoint := (endpoint_after_nested_stack entry loans.stack outside).trans ready.endpoint
  have output : PreparedState p s u :=
    ⟨frame,rootOutside,savedImage,present,sp,(saved 2 (by decide)).trans ready.enr,
      (saved 3 (by decide)).trans ready.record,(saved 11 (by decide)).trans ready.context,endpoint⟩
  exact ⟨u,trace,_,run,output,bound,returned,value,fits_result entry ready.stackOnly loans ready.endpoint label exclude,saved,cert,events,⟨loans,ready,label,exclude,child,completed⟩,expected⟩

end Discv5.NodeAdd.RISCV64
