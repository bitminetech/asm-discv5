import Proofs.Discv5NodeAddX86_64CountDecision

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

theorem count_second_registers {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)



    {counted : Cpu} {ct : List Discv5.Model.NodeCount.X86_64.Observation}
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64) :
    (countSecondCallState initial counted).regs.rdi = scratchBase initial ∧
    (countSecondCallState initial counted).regs.rsi = result.regs.rax ∧
    (countSecondCallState initial counted).regs.rdx = 2 ∧
    (countSecondCallState initial counted).regs.rsp = initial.regs.rsp - 96#64 ∧
    (countSecondCallState initial counted).rip = childPC initial.rip .count ∧
    (countSecondCallState initial counted).flags.df = false := by
  have regs := count_return_registers entry run equalDone done bucketDone accepted fitsDone complete
  simp [countSecondCallState, countSecondArg3, countSecondArg2, countSecondArg1, fullBucketState,
    countCompared, countSaved, movePC, Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
    Value.writeView_q, Value.trunc, Flags.sub, Flags.fromResult, sp, regs, BitVec.sub_sub]
  decide +kernel

theorem count_second_mem_outside {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)




    {counted : Cpu} (sp : counted.regs.rsp = initial.regs.rsp - 88#64)
    (mem : counted.mem = (countCallState initial last).mem)
    {p : Address} (outside : ¬(stack initial).Contains p) :
    (countSecondCallState initial counted).mem.read p = initial.mem.read p := by
  change (((countSecondArg3 initial counted).mem.writeSize .q ((countSecondArg3 initial counted).regs.rsp - 8#64) _).read p) = _
  have sp' : (countSecondArg3 initial counted).regs.rsp = initial.regs.rsp - 88#64 := by
    change counted.regs.rsp = _; exact sp
  rw [sp', BitVec.sub_sub]
  change ((counted.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [Discv5.Bucket.X86_64.writeN_outside]
  · rw [mem]; exact count_mem_outside entry run equalDone done bucketDone accepted fitsDone outside
  · intro j hj eq
    apply outside
    have h := Discv5.Bucket.X86_64.offset_in
      (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).1 hj
    exact (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).2 _ (by
      simpa [stackSlice] using eq ▸ h)

theorem count_second_return (initial counted : Cpu) :
    Discv5.Requirements.NodeCount.X86_64.continuation (countSecondCallState initial counted) = sitePC initial.rip ⟨67, by decide⟩ := by
  unfold Discv5.Requirements.NodeCount.X86_64.continuation Discv5.Requirements.NodeCount.X86_64.stack countSecondCallState
  change (((countSecondArg3 initial counted).mem.writeSize .q ((countSecondArg3 initial counted).regs.rsp - 8#64)
    (sitePC initial.rip ⟨67, by decide⟩)).readSize .q ((countSecondArg3 initial counted).regs.rsp - 8#64)) = _
  exact Discv5.Bucket.X86_64.read_write_word _ _ _

theorem count_second_image {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    {counted : Cpu} (sp : counted.regs.rsp = initial.regs.rsp - 88#64)
    (mem : counted.mem = (countCallState initial last).mem) :
    Discv5.Model.NodeCount.X86_64.ImageLoaded (childPC initial.rip .count) (countSecondCallState initial counted).mem := by
  intro site
  have loaded := entry.countImage site
  rw [← loaded]
  unfold Discv5.Model.NodeCount.X86_64.codeBytes
  apply List.map_congr_left
  intro i hi
  rw [count_second_mem_outside entry run equalDone done bucketDone accepted fitsDone sp mem]
  intro hit
  have member : childCode initial .count ∈ codeRegions initial := by simp [codeRegions]
  have ne : childCode initial .count ≠ stack initial := by
    intro eq; have h := congrArg Region.size eq; change Discv5.Model.NodeCount.Image.x86_64Bytes.length = 192 at h
    simp [Discv5.Model.NodeCount.Image.x86_64Bytes] at h
  apply entry.stackSeparate _ (List.mem_append_right _ member) ne _ hit
  have extent : ∀ site : Fin 31, Discv5.Model.NodeCount.X86_64.offsets[site.val]! +
      (Discv5.Model.NodeCount.X86_64.instructionAt site).len ≤ Discv5.Model.NodeCount.Image.x86_64Bytes.length := by decide +kernel
  unfold Discv5.Model.NodeCount.X86_64.sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (by
    have h := extent site
    have q := List.mem_range.mp hi
    change Discv5.Model.NodeCount.X86_64.offsets[site.val]! + i < Discv5.Model.NodeCount.Image.x86_64Bytes.length
    omega)

theorem count_second_context {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    {counted : Cpu} (sp : counted.regs.rsp = initial.regs.rsp - 88#64)
    (mem : counted.mem = (countCallState initial last).mem) :
    (countSecondCallState initial counted).mem.readSize .q (scratchBase initial + 8#64) = stateBase initial := by
  unfold stateBase
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro i hi
  apply count_second_mem_outside entry run equalDone done bucketDone accepted fitsDone sp mem
  intro hit
  have member : scratch initial ∈ readRegions initial := by simp [readRegions]
  have ne : scratch initial ≠ stack initial := by
    intro eq; have h := congrArg Region.size eq; change 32 = 192 at h; omega
  apply entry.stackSeparate (scratch initial) (List.mem_append_left _ member) ne _ hit
  rw [BitVec.add_assoc, show 8#64 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  exact Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) (show 8+i < 32 by omega)

theorem count_second_regions {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    {counted : Cpu} {ct : List Discv5.Model.NodeCount.X86_64.Observation}
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64)
    (mem : counted.mem = (countCallState initial last).mem) :
    Discv5.Requirements.NodeCount.X86_64.codeExtent (countSecondCallState initial counted) = childCode initial .count ∧
    Discv5.Requirements.NodeCount.X86_64.scratchExtent (countSecondCallState initial counted) = ⟨scratchBase initial,16⟩ ∧
    Discv5.Requirements.NodeCount.X86_64.tableExtent (countSecondCallState initial counted) = tableLoan initial ∧
    Discv5.Requirements.NodeCount.X86_64.stackExtent (countSecondCallState initial counted) = stackSlice initial 96 8 := by
  have regs := count_second_registers entry run equalDone done bucketDone accepted fitsDone complete sp
  have context := count_second_context entry run equalDone done bucketDone accepted fitsDone sp mem
  simp [Discv5.Requirements.NodeCount.X86_64.codeExtent, Discv5.Requirements.NodeCount.X86_64.scratchExtent,
    Discv5.Requirements.NodeCount.X86_64.tableExtent, Discv5.Requirements.NodeCount.X86_64.stackExtent,
    Discv5.Requirements.NodeCount.X86_64.scratch, Discv5.Requirements.NodeCount.X86_64.stack,
    Discv5.Model.NodeCount.X86_64.tableBase, Discv5.Reference.NodeCount.slots,
    Discv5.Reference.NodeCount.slotSize, childCode, childExtent, tableLoan, tableBase, stackSlice,
    regs, context]
  decide +kernel

theorem count_second_return_outside {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    ∀ site : Fin 31, sitePC initial.rip ⟨67, by decide⟩ ≠
      Discv5.Model.NodeCount.X86_64.sitePC (childPC initial.rip .count) site := by
  intro site eq
  have low := entry.codeBelow
  have caller : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have high : initial.rip.toNat + 449 ≤ 2^64 := entry.codeValid _ caller
  have ret : (sitePC initial.rip ⟨67, by decide⟩).toNat = initial.rip.toNat + 241 := by
    change (initial.rip + 241#64).toNat = _
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  have region : childCode initial .count ∈ codeRegions initial := by simp [codeRegions]
  have bound : ∀ i : Fin 31, Discv5.Model.NodeCount.X86_64.offsets[i.val]! <
      Discv5.Model.NodeCount.Image.x86_64Bytes.length := by decide +kernel
  have inCode : (childCode initial .count).Contains (Discv5.Model.NodeCount.X86_64.sitePC (childPC initial.rip .count) site) := by
    unfold Discv5.Model.NodeCount.X86_64.sitePC
    exact Discv5.Bucket.X86_64.offset_in (entry.codeValid _ region) (bound site)
  rw [← eq] at inCode
  have codeBase : (childPC initial.rip .count).toNat = initial.rip.toNat - 704 := by
    change (initial.rip - 704#64).toNat = _
    rw [BitVec.toNat_sub_of_le (by change 704 ≤ initial.rip.toNat; omega)]
    rfl
  change (childPC initial.rip .count).toNat ≤ (sitePC initial.rip ⟨67, by decide⟩).toNat ∧
    (sitePC initial.rip ⟨67, by decide⟩).toNat < (childPC initial.rip .count).toNat + Discv5.Model.NodeCount.Image.x86_64Bytes.length at inCode
  rw [codeBase, ret] at inCode
  have size : Discv5.Model.NodeCount.Image.x86_64Bytes.length = 99 := by decide +kernel
  omega

theorem count_second_entry {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    {counted : Cpu} {ct : List Discv5.Model.NodeCount.X86_64.Observation}
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64)
    (live : counted.ms = none) (mem : counted.mem = (countCallState initial last).mem) :
    Discv5.Requirements.NodeCount.X86_64.Entry (countAuthority g) (countSecondCallState initial counted) := by
  have regs := count_second_registers entry run equalDone done bucketDone accepted fitsDone complete sp
  have regions := count_second_regions entry run equalDone done bucketDone accepted fitsDone complete sp mem
  have frame := fits_return_frame entry run equalDone done bucketDone accepted fitsDone
  have context := count_second_context entry run equalDone done bucketDone accepted fitsDone sp mem
  have abi := X86_64.discv5_ip_fits.equal.abi (fitsAuthority g) _ _ _
    (fits_entry entry run equalDone done bucketDone accepted) fitsDone
  have direction := congrArg (fun c : Cpu => c.flags.df) abi.2.2.2.2
  change last.flags.df = (fitsCallState initial result).flags.df at direction
  have cleared := (fits_call_live entry run equalDone done bucketDone).2
  have callerMember : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have countMember : childCode initial .count ∈ codeRegions initial := by simp [codeRegions]
  have scratchMember : scratch initial ∈ readRegions initial := by simp [readRegions]
  have tableMember : tableLoan initial ∈ readRegions initial := by simp [readRegions]
  have stackMember : stack initial ∈ readRegions initial := by simp [readRegions]
  have scratchPart := forward_slice (scratch initial) (entry.readValid _ scratchMember) 0 16 (by omega) (by change 0+16 ≤ 32; omega)
  have returnPart := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have retInside : (callerCode initial).Contains (sitePC initial.rip ⟨67, by decide⟩) := by
    have h := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ callerMember) (show 241 < 449 by decide)
    simpa [sitePC, offsets, callerCode] using h
  have retPermit := entry.codeGrant _ callerMember _ retInside
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [regs.2.2.2.2.1]; exact count_second_image entry run equalDone done bucketDone accepted fitsDone sp mem
  · rw [regions.1]; exact entry.codeValid _ countMember
  · rw [regions.1]; exact entry.codeGrant _ countMember
  · exact live
  · rw [regions.2.1]; simpa [scratch] using scratchPart.1
  · rw [regions.2.2.1]; exact entry.readValid _ tableMember
  · rw [regions.2.2.2]; exact returnPart.1
  · change ((countSecondCallState initial counted).mem.readSize .q ((countSecondCallState initial counted).regs.rdi + 8#64)).toNat + _ < _
    rw [regs.1, context]
    have h := entry.stateExtent
    change (stateBase initial).toNat + 2096 < 2^64
    omega
  · change Discv5.Model.NodeCount.X86_64.tableBase (countSecondCallState initial counted) ≠ 0#64
    unfold Discv5.Model.NodeCount.X86_64.tableBase
    rw [regs.1]
    change (countSecondCallState initial counted).mem.readSize .q (scratchBase initial + 8#64) + 2096#64 ≠ 0#64
    rw [context]
    intro eq
    have h := table_base_positive entry
    change 0 < (stateBase initial + 2096#64).toNat at h
    have z := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat] at z
    omega
  · rw [regions.2.1]
    intro p hp
    apply entry.readGrant _ scratchMember p
    apply scratchPart.2
    simpa [scratch] using hp
  · rw [regions.2.2.1]; exact entry.readGrant _ tableMember
  · rw [regions.2.2.2]
    intro p hp
    exact entry.readGrant _ stackMember p (returnPart.2 p hp)
  · change (countSecondCallState initial counted).regs.rsp.toNat % 16 = 8
    rw [regs.2.2.2.1, ← (count_call_registers entry run equalDone done bucketDone accepted fitsDone).2.2.2.1]
    exact (count_entry entry run equalDone done bucketDone accepted fitsDone).stackAligned
  · exact regs.2.2.2.2.2
  · rw [count_second_return]; exact retPermit.2
  · rw [count_second_return]; exact retPermit.1
  · rw [count_second_return, regs.2.2.2.2.1]
    exact count_second_return_outside entry

theorem count_second_completed {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    {counted : Cpu} {ct : List Discv5.Model.NodeCount.X86_64.Observation}
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64)
    (live : counted.ms = none) (mem : counted.mem = (countCallState initial last).mem) :
    ∃ resultState countTrace,
      Discv5.Requirements.NodeCount.X86_64.Completed (countSecondCallState initial counted) resultState countTrace ∧
      countTrace.length ≤ Discv5.Requirements.NodeCount.X86_64.bound ∧
      Discv5.Requirements.NodeCount.X86_64.returnValues resultState =
        Discv5.Requirements.NodeCount.X86_64.referenceResult (countSecondCallState initial counted) ∧
      resultState.rip = sitePC initial.rip ⟨67, by decide⟩ ∧ resultState.ms = none ∧
      resultState.regs.rsp = initial.regs.rsp - 88#64 ∧
      resultState.mem = (countSecondCallState initial counted).mem := by
  have ce := count_second_entry entry run equalDone done bucketDone accepted fitsDone complete sp live mem
  obtain ⟨resultState,countTrace,completeSecond,bound⟩ := (X86_64.discv5_node_count.equal.termination (countAuthority g) _ ce).1
  have value := X86_64.discv5_node_count.equal.reference (countAuthority g) _ _ _ ce completeSecond
  have abi := X86_64.discv5_node_count.equal.abi (countAuthority g) _ _ _ ce completeSecond
  have safe := (X86_64.discv5_node_count.equal.memorySafety (countAuthority g) _ ce).1 resultState countTrace completeSecond.1
  have memory := congrArg (fun s : Cpu => s.mem) abi.2.1
  change resultState.mem = (countSecondCallState initial counted).mem at memory
  have sp : resultState.regs.rsp = initial.regs.rsp - 88#64 := by
    rw [abi.2.2]
    change (countSecondCallState initial counted).regs.rsp + 8#64 = _
    rw [(count_second_registers entry run equalDone done bucketDone accepted fitsDone complete sp).2.2.2.1]
    bv_decide
  exact ⟨resultState,countTrace,completeSecond,bound,value,abi.1.trans (count_second_return initial counted),safe.2,sp,memory⟩

end Discv5.NodeAdd.X86_64
