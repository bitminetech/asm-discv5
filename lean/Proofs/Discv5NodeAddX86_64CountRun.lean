import Proofs.Discv5NodeAddX86_64CountEntry
import Equal.Discv5NodeCountX86_64

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd
set_option maxRecDepth 8000

theorem count_completed {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs) :
    ∃ counted countTrace,
      Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted countTrace ∧
      countTrace.length ≤ Discv5.Requirements.NodeCount.X86_64.bound ∧
      Discv5.Requirements.NodeCount.X86_64.returnValues counted =
        Discv5.Requirements.NodeCount.X86_64.referenceResult (countCallState initial last) ∧
      counted.rip = sitePC initial.rip ⟨58, by decide⟩ ∧ counted.ms = none ∧
      counted.regs.rsp = initial.regs.rsp - 88#64 ∧
      counted.mem = (countCallState initial last).mem := by
  have ce := count_entry entry run equalDone done bucketDone accepted fitsDone
  obtain ⟨counted,countTrace,complete,bound⟩ := (X86_64.discv5_node_count.equal.termination (countAuthority g) _ ce).1
  have value := X86_64.discv5_node_count.equal.reference (countAuthority g) _ _ _ ce complete
  have abi := X86_64.discv5_node_count.equal.abi (countAuthority g) _ _ _ ce complete
  have safe := (X86_64.discv5_node_count.equal.memorySafety (countAuthority g) _ ce).1 counted countTrace complete.1
  have memory := congrArg (fun s : Cpu => s.mem) abi.2.1
  change counted.mem = (countCallState initial last).mem at memory
  have sp : counted.regs.rsp = initial.regs.rsp - 88#64 := by
    rw [abi.2.2]
    change (countCallState initial last).regs.rsp + 8#64 = _
    rw [(count_call_registers entry run equalDone done bucketDone accepted fitsDone).2.2.2.1]
    bv_decide
  exact ⟨counted,countTrace,complete,bound,value,abi.1.trans (count_call_return initial last),safe.2,sp,memory⟩

end Discv5.NodeAdd.X86_64
