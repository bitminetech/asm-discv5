import Proofs.Discv5NodeAddX86_64FitsReference

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem fits_return_frame {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs) :
    last.rip = sitePC initial.rip ⟨52, by decide⟩ ∧ last.ms = none ∧
    last.regs.rsp = initial.regs.rsp - 88#64 ∧
    (∀ p, ¬(stack initial).Contains p → last.mem.read p = initial.mem.read p) := by
  have childEntry := fits_entry entry run equalDone done bucketDone accepted
  have abi := X86_64.discv5_ip_fits.equal.abi (fitsAuthority g) _ _ _ childEntry fitsDone
  have stable := (X86_64.discv5_ip_fits.equal.memorySafety (fitsAuthority g) _ _ _ childEntry fitsDone).2
  refine ⟨abi.1.trans (fits_call_return initial result), abi.2.2.1, ?_, ?_⟩
  · rw [abi.2.1, (fits_call_registers entry run equalDone done bucketDone).2.2.2.2.1]
    bv_decide
  · intro p outside
    rw [stable p (by
      rw [(fits_regions entry run equalDone done bucketDone).2.2.2.2.2.2.2.1]
      intro hit
      exact outside ((stack_slice_nat entry (offset := 192) (width := 96) (by omega) (by omega)).2 p hit))]
    exact fits_mem_outside entry run equalDone done bucketDone outside

theorem fits_return_cursor {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs) :
    Cursor initial ⟨52, by decide⟩ last := by
  have frame := fits_return_frame entry run equalDone done bucketDone accepted fitsDone
  refine ⟨frame.1, frame.2.1, ?_⟩
  change memoryImage initial.rip last.mem = Image.x86_64
  have loaded := entry.ownImage
  change memoryImage initial.rip initial.mem = Image.x86_64 at loaded
  rw [← loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i inRange
  apply congrArg UInt8.ofBitVec
  apply frame.2.2.2
  intro inStack
  have member : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have ne : callerCode initial ≠ stack initial := by
    intro eq; have h := congrArg Region.size eq; change 449 = 192 at h; omega
  exact entry.stackSeparate (callerCode initial) (List.mem_append_right _ member) ne _ inStack
    (Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (List.mem_range.mp inRange))

def fitsResultTest (initial last : Cpu) := testRegister last .rax (sitePC initial.rip ⟨53, by decide⟩)

theorem fits_result_test {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs) :
    Replay initial.rip (continuation initial) last [event initial.rip ⟨52, by decide⟩] (fitsResultTest initial last) ∧
      Cursor initial ⟨53, by decide⟩ (fitsResultTest initial last) ∧
      (fitsResultTest initial last).flags.zf = (last.regs.rax == 0#64) := by
  obtain ⟨path, cursor, flag⟩ := (fits_return_cursor entry run equalDone done bucketDone accepted fitsDone).testRegisterAt
    (j := ⟨53, by decide⟩) entry .rax (by decide +kernel) (by decide +kernel)
  exact ⟨path, cursor, flag⟩

theorem fits_decision {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs) :
    if last.regs.rax = 0#64 then
      Replay initial.rip (continuation initial) (fitsResultTest initial last) [event initial.rip ⟨53, by decide⟩]
        ((fitsResultTest initial last).setRip (sitePC initial.rip ⟨109, by decide⟩)) ∧
      Cursor initial ⟨109, by decide⟩ ((fitsResultTest initial last).setRip (sitePC initial.rip ⟨109, by decide⟩))
    else
      Replay initial.rip (continuation initial) (fitsResultTest initial last) [event initial.rip ⟨53, by decide⟩]
        ((fitsResultTest initial last).setRip (sitePC initial.rip ⟨54, by decide⟩)) ∧
      Cursor initial ⟨54, by decide⟩ ((fitsResultTest initial last).setRip (sitePC initial.rip ⟨54, by decide⟩)) := by
  obtain ⟨_, cursor, flag⟩ := fits_result_test entry run equalDone done bucketDone accepted fitsDone
  by_cases zero : last.regs.rax = 0#64
  · simp only [zero, if_pos]
    apply cursor.branchAt entry .e 242 true 6 (by decide +kernel)
    · change (fitsResultTest initial last).flags.zf = true
      rw [flag]; simp [zero]
    · decide +kernel
  · simp only [zero]
    apply cursor.branchAt entry .e 242 false 6 (by decide +kernel)
    · change (fitsResultTest initial last).flags.zf = false
      rw [flag]; simp [zero]
    · decide +kernel

theorem fits_result_reference {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs) :
    (last.regs.rax != 0#64) =
      fits (view initial) (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).2
        (BitVec.ofNat 64 (Discv5.Bucket.reference (view initial).localId (decodedRecord initial enr).id)) 0 := by
  have childEntry := fits_entry entry run equalDone done bucketDone accepted
  have value := X86_64.discv5_ip_fits.equal.reference (fitsAuthority g) _ _ _ childEntry fitsDone
  have bucketValue := X86_64.discv5_bucket.equal.reference (bucketAuthority g) _ _ _
    (bucket_entry entry run equalDone done) bucketDone
  rw [bucket_reference_original entry run equalDone done] at bucketValue
  rw [value, fits_result entry run equalDone done bucketDone, bucketValue]

end Discv5.NodeAdd.X86_64
