import Proofs.Discv5NodeAddX86_64BucketPrepare

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def bucketAuthority (g : Grants) : Discv5.Bucket.X86_64.Authority := ⟨⟨g.read, g.exec⟩, g.write⟩

theorem bucket_entry {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    Discv5.Bucket.X86_64.Entry (bucketAuthority g) (bucketCallState initial found) := by
  have regs := bucket_call_registers entry run equalDone done
  have reg := bucket_regions entry run equalDone done
  have loans := bucket_read_loans entry run equalDone done
  have live := bucket_call_live entry run equalDone done
  have bounds := bucket_stack_bounds entry run equalDone done
  have stackCan := bucket_stack_canonical entry run equalDone done
  have codeCan := bucket_code_canonical entry
  have bucketMember : childCode initial .bucket ∈ codeRegions initial := by simp [codeRegions]
  have logMember : logCode initial ∈ codeRegions initial := by simp [codeRegions]
  have callerMember : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have stateMember : stateHeader initial ∈ readRegions initial := by simp [readRegions]
  have enrMember : enrInput initial ∈ readRegions initial := by simp [readRegions]
  have stackRead : stack initial ∈ readRegions initial := by simp [readRegions]
  have stackWrite : stack initial ∈ writeRegions initial := by simp [writeRegions]
  have stateSlice := forward_slice (stateHeader initial) (entry.readValid _ stateMember) 72 32 (by omega) (by change 72+32 ≤ 2096; omega)
  have enrSlice := forward_slice (enrInput initial) (entry.readValid _ enrMember) 0 32 (by omega) (by change 0+32 ≤ 128; omega)
  have stackPart := stack_slice_nat entry (offset := 160) (width := 64) (by omega) (by omega)
  have returnPart := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have retInside : (callerCode initial).Contains (sitePC initial.rip ⟨46, by decide⟩) := by
    have h := offset_in (entry.codeValid _ callerMember) (show 164 < 449 by decide)
    simpa [sitePC, offsets, callerCode] using h
  have retPermit := entry.codeGrant _ callerMember _ retInside
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact live.1
  · rw [regs.2.2.2]; exact bucket_loaded entry run equalDone done
  · rw [regs.2.2.2]; exact bucket_log_loaded entry run equalDone done
  · rw [reg.1]; exact entry.codeValid _ bucketMember
  · rw [reg.2.1]; exact entry.codeValid _ logMember
  · rw [regs.2.2.2]
    change 7584 ≤ (initial.rip - 880#64).toNat
    rw [BitVec.toNat_sub_of_le (by change 880 ≤ initial.rip.toNat; have := entry.codeBelow; omega)]
    change 7584 ≤ initial.rip.toNat - 880
    have := entry.codeBelow
    omega
  · rw [reg.2.1, reg.1]; exact bucket_code_separate entry
  · exact bounds.1
  · exact bounds.2
  · rw [reg.2.2.2.2.2]; exact returnPart.1
  · exact stackCan.2
  · exact live.2
  · rw [regs.1]
    have extent := entry.stateExtent
    omega
  · exact loans.1
  · exact loans.2.1
  · rw [reg.1]; intro p hp; exact (entry.codeGrant _ bucketMember p hp).1
  · rw [reg.2.1]; intro p hp; exact (entry.codeGrant _ logMember p hp).1
  · intro p hp; exact (loans.2.2.1 p hp).1
  · intro p hp; exact (loans.2.2.2 p hp).1
  · rw [reg.2.2.2.2.1]; intro p hp; exact (entry.readGrant _ stackRead p (stackPart.2 p hp)).1
  · rw [reg.2.2.2.2.1]; intro p hp; exact (entry.writeGrant _ stackWrite p (stackPart.2 p hp)).1
  · rw [reg.2.2.2.2.2]; intro p hp; exact (entry.readGrant _ stackRead p (returnPart.2 p hp)).1
  · rw [reg.2.2.2.2.1, reg.1, reg.2.1, reg.2.2.1, reg.2.2.2.1, reg.2.2.2.2.2]
    intro p hp
    have hit := stackPart.2 p hp
    have bucketNe : childCode initial .bucket ≠ stack initial := by
      intro eq
      have h := congrArg Region.size eq
      change Discv5.Bucket.X86_64.image.length = 192 at h
      simp [Discv5.Bucket.X86_64.image] at h
    have logNe : logCode initial ≠ stack initial := by
      intro eq
      have h := congrArg Region.size eq
      change Discv5.LogDistance.X86_64.byteImage.length = 192 at h
      have neq : Discv5.LogDistance.X86_64.byteImage.length ≠ 192 := by decide +kernel
      exact neq h
    have stateNe : stateHeader initial ≠ stack initial := by
      intro eq; have h := congrArg Region.size eq; change 2096 = 192 at h; omega
    have enrNe : enrInput initial ≠ stack initial := by
      intro eq; have h := congrArg Region.size eq; change 128 = 192 at h; omega
    refine ⟨entry.stackSeparate _ (List.mem_append_right _ bucketMember) bucketNe p hit,
      entry.stackSeparate _ (List.mem_append_right _ logMember) logNe p hit, ?_, ?_,
      find_stack_return_separate entry p hp⟩
    · intro inside
      apply entry.stackSeparate _ (List.mem_append_left _ stateMember) stateNe p hit
      apply stateSlice.2
      simpa [stateHeader] using inside
    · intro inside
      apply entry.stackSeparate _ (List.mem_append_left _ enrMember) enrNe p hit
      apply enrSlice.2
      simpa [enrInput] using inside
  · exact stackCan.1
  · rw [regs.2.2.2]; exact codeCan.1
  · rw [regs.2.2.2]; exact codeCan.2.1
  · rw [regs.2.2.2]; exact codeCan.2.2.1
  · rw [regs.2.2.2]; exact codeCan.2.2.2
  · rw [bucket_call_return]; exact retPermit.2
  · rw [bucket_call_return]; exact retPermit.1
  · rw [bucket_call_return, reg.1, reg.2.1, reg.2.2.2.2.1]
    refine ⟨(bucket_return_separate entry).1, (bucket_return_separate entry).2, ?_⟩
    intro hit
    have callerNe : callerCode initial ≠ stack initial := by
      intro eq; have h := congrArg Region.size eq; change 449 = 192 at h; omega
    exact entry.stackSeparate _ (List.mem_append_right _ callerMember) callerNe _ (stackPart.2 _ hit) retInside

end Discv5.NodeAdd.X86_64
