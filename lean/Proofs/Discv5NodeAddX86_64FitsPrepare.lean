import Proofs.Discv5NodeAddX86_64BucketLift

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def fitsArg1 (initial s : Cpu) := movePC s .r13 s.regs.rax (sitePC initial.rip ⟨47, by decide⟩)
def fitsArg2 (initial s : Cpu) := movePC (fitsArg1 initial s) .rdi (fitsArg1 initial s).regs.r15 (sitePC initial.rip ⟨48, by decide⟩)
def fitsArg3 (initial s : Cpu) := movePC (fitsArg2 initial s) .rsi (fitsArg2 initial s).regs.rsp (sitePC initial.rip ⟨49, by decide⟩)
def fitsArg4 (initial s : Cpu) := movePC (fitsArg3 initial s) .rdx (fitsArg3 initial s).regs.r13 (sitePC initial.rip ⟨50, by decide⟩)
def fitsArg5 (initial s : Cpu) := zeroRegister (fitsArg4 initial s) .rcx (sitePC initial.rip ⟨51, by decide⟩)

theorem fits_prepare_exact {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace) :
    Replay initial.rip (continuation initial) result
      [event initial.rip ⟨46, by decide⟩, event initial.rip ⟨47, by decide⟩,
       event initial.rip ⟨48, by decide⟩, event initial.rip ⟨49, by decide⟩, event initial.rip ⟨50, by decide⟩]
      (fitsArg5 initial result) ∧ Cursor initial ⟨51, by decide⟩ (fitsArg5 initial result) := by
  have start := bucket_return_cursor entry run equalDone done bucketDone
  obtain ⟨a, ac⟩ := start.moveAt (j := ⟨47, by decide⟩) entry .r13 .rax 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨47, by decide⟩ (fitsArg1 initial result) at ac
  obtain ⟨b, bc⟩ := ac.moveAt (j := ⟨48, by decide⟩) entry .rdi .r15 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨48, by decide⟩ (fitsArg2 initial result) at bc
  obtain ⟨c, cc⟩ := bc.moveAt (j := ⟨49, by decide⟩) entry .rsi .rsp 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨49, by decide⟩ (fitsArg3 initial result) at cc
  obtain ⟨d, dc⟩ := cc.moveAt (j := ⟨50, by decide⟩) entry .rdx .r13 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨50, by decide⟩ (fitsArg4 initial result) at dc
  obtain ⟨e, ec⟩ := dc.zeroAt (j := ⟨51, by decide⟩) entry .rcx 2 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨51, by decide⟩ (fitsArg5 initial result) at ec
  exact ⟨(((a.append b).append c).append d).append e, ec⟩

theorem fits_prepare {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace) :
    ∃ path, Replay initial.rip (continuation initial) result path (fitsArg5 initial result) ∧
      Cursor initial ⟨51, by decide⟩ (fitsArg5 initial result) ∧ path.length = 5 := by
  have exact := fits_prepare_exact entry run equalDone done bucketDone
  exact ⟨_, exact.1, exact.2, rfl⟩

end Discv5.NodeAdd.X86_64
