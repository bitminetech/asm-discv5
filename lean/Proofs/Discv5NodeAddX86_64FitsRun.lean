import Proofs.Discv5NodeAddX86_64FitsWitness
import Equal.Discv5IPFitsX86_64

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 4096

theorem fits_completed {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64) :
    ∃ last fitsTrace,
      Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fitsTrace ∧
      fitsTrace.length ≤ 236 * Discv5.IPFits.X86_64.slots + 100 ∧
      last.regs.rax = Discv5.IPFits.X86_64.result (fitsCallState initial result) ∧
      last.rip = sitePC initial.rip ⟨52, by decide⟩ ∧ last.ms = none ∧
      last.regs.rsp = initial.regs.rsp - 88#64 ∧
      (∀ event ∈ fitsTrace, Discv5.IPFits.X86_64.Granted (fitsAuthority g) (fitsCallState initial result) event) ∧
      (∀ p, ¬(stackSlice initial 192 96).Contains p →
        last.mem.read p = (fitsCallState initial result).mem.read p) := by
  have childEntry := fits_entry entry run equalDone done bucketDone accepted
  obtain ⟨last,fitsTrace,complete,bound,_,_⟩ := X86_64.discv5_ip_fits.equal.termination (fitsAuthority g) _ childEntry
  have value := X86_64.discv5_ip_fits.equal.reference (fitsAuthority g) _ _ _ childEntry complete
  have abi := X86_64.discv5_ip_fits.equal.abi (fitsAuthority g) _ _ _ childEntry complete
  have safety := X86_64.discv5_ip_fits.equal.memorySafety (fitsAuthority g) _ _ _ childEntry complete
  have sp : last.regs.rsp = initial.regs.rsp - 88#64 := by
    rw [abi.2.1, (fits_call_registers entry run equalDone done bucketDone).2.2.2.2.1]
    bv_decide
  exact ⟨last,fitsTrace,complete,bound,value,abi.1.trans (fits_call_return initial result),abi.2.2.1,sp,
    safety.1, by simpa [Discv5.IPFits.X86_64.PrivateFrame, (fits_regions entry run equalDone done bucketDone).2.2.2.2.2.2.2.1] using safety.2⟩

end Discv5.NodeAdd.X86_64
