import Proofs.Discv5NodeAddX86_64FitsEntry

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def fitsAuthority (g : Grants) : Discv5.IPFits.X86_64.Grants := ⟨⟨g.exec, g.read⟩, g.write⟩

theorem fits_entry {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64) :
    Discv5.IPFits.X86_64.Entry (fitsAuthority g) (fitsCallState initial result) := by
  have reg := fits_regions entry run equalDone done bucketDone
  have regs := fits_call_registers entry run equalDone done bucketDone
  have live := fits_call_live entry run equalDone done bucketDone
  have bounds := fits_stack_bounds entry run equalDone done bucketDone
  have fitMember : childCode initial .fits ∈ codeRegions initial := by simp [codeRegions]
  have lanMember : lanCode initial ∈ codeRegions initial := by simp [codeRegions]
  have prefMember : prefixCode initial ∈ codeRegions initial := by simp [codeRegions]
  have callerMember : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have stateMember : stateHeader initial ∈ readRegions initial := by simp [readRegions]
  have tableMember : tableLoan initial ∈ readRegions initial := by simp [readRegions]
  have scratchMember : scratch initial ∈ readRegions initial := by simp [readRegions]
  have stackRead : stack initial ∈ readRegions initial := by simp [readRegions]
  have stackWrite : stack initial ∈ writeRegions initial := by simp [writeRegions]
  have statePart := forward_slice (stateHeader initial) (entry.readValid _ stateMember) 2056 40 (by omega) (by change 2056+40 ≤ 2096; omega)
  have scratchPart := forward_slice (scratch initial) (entry.readValid _ scratchMember) 8 8 (by omega) (by change 8+8 ≤ 32; omega)
  have stackPart := stack_slice_nat entry (offset := 192) (width := 96) (by omega) (by omega)
  have candidatePart := stack_slice_nat entry (offset := 80) (width := 24) (by omega) (by omega)
  have returnPart := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have retPermit := entry.codeGrant _ callerMember _ (fits_return_inside entry)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact live.1
  · rw [regs.2.2.2.2.2]; exact fits_image entry run equalDone done bucketDone
  · rw [regs.2.2.2.2.2]; exact fits_lan_image entry run equalDone done bucketDone
  · rw [regs.2.2.2.2.2]; exact fits_prefix_image entry run equalDone done bucketDone
  · rw [regs.2.2.2.2.2]; exact fits_code_below entry
  · rw [reg.1]; exact entry.codeValid _ fitMember
  · rw [regs.1]; have h := entry.readValid _ scratchMember; change (scratchBase initial).toNat + 32 ≤ 2^64 at h; omega
  · unfold Discv5.IPFits.X86_64.candidateBase
    rw [regs.2.1]; exact (stack_slice_nat entry (offset := 88) (width := 32) (by omega) (by omega)).1
  · rw [fits_stateBase entry run equalDone done bucketDone]; exact entry.stateExtent
  · exact fits_family entry run equalDone done bucketDone accepted
  · exact fits_prefix_bound entry run equalDone done bucketDone
  · exact bounds.1
  · exact bounds.2
  · exact live.2
  · rw [reg.2.2.2.2.2.2.2.2]; exact returnPart.1
  · rw [regs.2.2.2.2.1, ← (bucket_call_registers entry run equalDone done).2.2.1]
    exact (bucket_stack_canonical entry run equalDone done).2
  · rw [fits_call_return]; exact retPermit.2
  · rw [fits_call_return]; exact retPermit.1
  · rw [fits_call_return]
    simp only [Discv5.IPFits.X86_64.codeLoans, List.mem_cons, List.not_mem_nil, or_false]
    rw [reg.1, reg.2.1, reg.2.2.1]
    intro r member
    rcases member with rfl | rfl | rfl
    · exact (fits_return_separate entry).1
    · exact (fits_return_separate entry).2.1
    · exact (fits_return_separate entry).2.2
  · rw [reg.2.2.2.2.2.2.2.1]
    intro r member
    simp only [Discv5.IPFits.X86_64.codeLoans, Discv5.IPFits.X86_64.inputLoans,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rw [reg.1, reg.2.1, reg.2.2.1, reg.2.2.2.1, reg.2.2.2.2.1,
      reg.2.2.2.2.2.1, reg.2.2.2.2.2.2.1, reg.2.2.2.2.2.2.2.2] at member
    have outer {r : Region} (mem : r ∈ readRegions initial ++ codeRegions initial)
        (ne : r ≠ stack initial) : r.Disjoint (stackSlice initial 192 96) := by
      intro p hr hs
      exact entry.stackSeparate r mem ne p (stackPart.2 p hs) hr
    have fitNe : childCode initial .fits ≠ stack initial := by
      intro e; have h := congrArg Region.size e; change Discv5.IPFits.Image.x86_64.length = 192 at h
      simp [Discv5.IPFits.Image.x86_64] at h
    have lanNe : lanCode initial ≠ stack initial := by
      intro e; have h := congrArg Region.size e; change Discv5.IPLAN.Image.x86_64.length = 192 at h
      simp [Discv5.IPLAN.Image.x86_64] at h
    have prefNe : prefixCode initial ≠ stack initial := by
      intro e; have h := congrArg Region.size e; change Discv5.Model.PrefixEqual.Image.x86_64Bytes.length = 192 at h
      simp [Discv5.Model.PrefixEqual.Image.x86_64Bytes] at h
    have scratchNe : scratch initial ≠ stack initial := by
      intro e; have h := congrArg Region.size e; change 32 = 192 at h; omega
    have stateNe : stateHeader initial ≠ stack initial := by
      intro e; have h := congrArg Region.size e; change 2096 = 192 at h; omega
    have tableNe : tableLoan initial ≠ stack initial := by
      intro e; have h := congrArg Region.size e; change 442*448 = 192 at h; omega
    rcases member with (rfl | rfl | rfl) | rfl | rfl | rfl | rfl | rfl
    · exact outer (List.mem_append_right _ fitMember) fitNe
    · exact outer (List.mem_append_right _ lanMember) lanNe
    · exact outer (List.mem_append_right _ prefMember) prefNe
    · intro p hp hs
      apply outer (List.mem_append_left _ scratchMember) scratchNe p _ hs
      apply scratchPart.2; simpa [scratch] using hp
    · intro p hp hs
      exact stack_slices_separate entry (a := 192) (b := 80) (aw := 96) (bw := 24) (by omega) (by omega) (by omega) p hs hp
    · intro p hp hs
      apply outer (List.mem_append_left _ stateMember) stateNe p _ hs
      apply statePart.2; simpa [stateHeader] using hp
    · exact outer (List.mem_append_left _ tableMember) tableNe
    · intro p hp hs
      exact stack_slices_separate entry (a := 192) (b := 96) (aw := 96) (bw := 8) (by omega) (by omega) (by omega) p hs hp
  · intro r member p hp
    simp only [Discv5.IPFits.X86_64.codeLoans, List.mem_cons, List.not_mem_nil, or_false] at member
    rw [reg.1, reg.2.1, reg.2.2.1] at member
    rcases member with rfl | rfl | rfl
    · exact (entry.codeGrant _ fitMember p hp).symm
    · exact (entry.codeGrant _ lanMember p hp).symm
    · exact (entry.codeGrant _ prefMember p hp).symm
  · intro r member p hp
    simp only [Discv5.IPFits.X86_64.inputLoans, List.mem_cons, List.not_mem_nil, or_false] at member
    rw [reg.2.2.2.2.2.2.2.1, reg.2.2.2.1, reg.2.2.2.2.1,
      reg.2.2.2.2.2.1, reg.2.2.2.2.2.2.1, reg.2.2.2.2.2.2.2.2] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (entry.readGrant _ stackRead p (stackPart.2 p hp)).symm
    · apply (entry.readGrant _ scratchMember p _).symm
      apply scratchPart.2; simpa [scratch] using hp
    · exact (entry.readGrant _ stackRead p (candidatePart.2 p hp)).symm
    · apply (entry.readGrant _ stateMember p _).symm
      apply statePart.2; simpa [stateHeader] using hp
    · exact (entry.readGrant _ tableMember p hp).symm
    · exact (entry.readGrant _ stackRead p (returnPart.2 p hp)).symm
  · rw [reg.2.2.2.2.2.2.2.1]
    intro p hp
    exact (entry.writeGrant _ stackWrite p (stackPart.2 p hp)).1

end Discv5.NodeAdd.X86_64
