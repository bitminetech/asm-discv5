import Proofs.Discv5NodeAddRISCV64FitsResult
import Proofs.Discv5NodeAddRISCV64PublicReference

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

theorem fits_public {p q : Placement} {a b u v ta tb : Machine} {base bucket excluded : Address}
    {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry p a base left) (entryB : Entry q b base right)
    (same : PublicEq p q a b left right)
    (loanA : FitsLoans p a u) (loanB : FitsLoans q b v)
    (frameA : PreparedState p a u) (frameB : PreparedState q b v)
    (bucketA : u.regs.get? .x12 = some bucket) (bucketB : v.regs.get? .x12 = some bucket)
    (excludeA : u.regs.get? .x13 = some excluded) (excludeB : v.regs.get? .x13 = some excluded)
    (link : u.regs.get? .x1 = v.regs.get? .x1)
    (childA : Discv5.IPFits.RISCV64.Entry p u (childPC base .fits))
    (childB : Discv5.IPFits.RISCV64.Entry q v (childPC base .fits))
    {ea eb : List Discv5.IPFits.RISCV64.Event}
    (runA : Discv5.IPFits.RISCV64.Completed (childPC base .fits) u ta ea)
    (runB : Discv5.IPFits.RISCV64.Completed (childPC base .fits) v tb eb) : ea = eb := by
  have result : EndpointResult p a = EndpointResult q b := public_endpoint_agrees entryA entryB same
  have pub : Discv5.IPFits.RISCV64.PublicEq p q u v (childPC base .fits) (childPC base .fits) := by
    refine {
      policy := by rw [fits_policy entryA frameA.stackOnly loanA, fits_policy entryB frameB.stackOnly loanB, same.policy]
      candidate := by rw [fits_candidate loanA frameA.endpoint, fits_candidate loanB frameB.endpoint, result]
      bucket := by simp only [bucketA,bucketB]
      excluded := by simp only [excludeA,excludeB]
      slot := ?_
      code := rfl
      stackPointer := by simp [Discv5.IPFits.RISCV64.stackPointer,frameA.stack,frameB.stack,localStack,same.sp]
      continuation := by simp [Discv5.IPFits.RISCV64.returnPC,link]
      context := by rw [loanA.context,loanB.context,same.scratch]
      state := by rw [loanA.state,loanB.state,same.stateAddress]
      candidatePointer := by rw [loanA.candidate,loanB.candidate]; simp [endpointBuffer,localStack,same.sp]
    }
    intro i fit
    have fields := same.slots i fit
    rw [fits_slot entryA frameA.stackOnly loanA fit, fits_slot entryB frameB.stackOnly loanB fit]
    simp only [public_slot_address same,fields.marker,fields.bucket,fields.endpoint]
  exact RISCV64.discv5_ip_fits.equal.publicTrace p q u v _ _ ta tb ea eb childA childB pub runA runB

end Discv5.NodeAdd.RISCV64
