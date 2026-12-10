import Proofs.Discv5NodeAddX86_64CountPrepare

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd
open Discv5.Bucket.X86_64 (offset_in)
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def countAuthority (g : Grants) : Discv5.Requirements.NodeCount.X86_64.Authority := ⟨g.read,g.exec⟩

theorem count_regions {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs) :
    Discv5.Requirements.NodeCount.X86_64.codeExtent (countCallState initial last) = childCode initial .count ∧
    Discv5.Requirements.NodeCount.X86_64.scratchExtent (countCallState initial last) = ⟨scratchBase initial,16⟩ ∧
    Discv5.Requirements.NodeCount.X86_64.tableExtent (countCallState initial last) = tableLoan initial ∧
    Discv5.Requirements.NodeCount.X86_64.stackExtent (countCallState initial last) = stackSlice initial 96 8 := by
  have regs := count_call_registers entry run equalDone done bucketDone accepted fitsDone
  have context := count_context_value entry run equalDone done bucketDone accepted fitsDone
  simp [Discv5.Requirements.NodeCount.X86_64.codeExtent, Discv5.Requirements.NodeCount.X86_64.scratchExtent,
    Discv5.Requirements.NodeCount.X86_64.tableExtent, Discv5.Requirements.NodeCount.X86_64.stackExtent,
    Discv5.Requirements.NodeCount.X86_64.scratch, Discv5.Requirements.NodeCount.X86_64.stack,
    Discv5.Model.NodeCount.X86_64.tableBase, Discv5.Reference.NodeCount.slots,
    Discv5.Reference.NodeCount.slotSize, childCode, childExtent, tableLoan, tableBase, stackSlice,
    regs, context]
  decide +kernel

theorem count_image {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs) :
    Discv5.Model.NodeCount.X86_64.ImageLoaded (childPC initial.rip .count) (countCallState initial last).mem := by
  intro site
  have loaded := entry.countImage site
  rw [← loaded]
  unfold Discv5.Model.NodeCount.X86_64.codeBytes
  apply List.map_congr_left
  intro i hi
  rw [count_mem_outside entry run equalDone done bucketDone accepted fitsDone]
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
  exact offset_in (entry.codeValid _ member) (by
    have h := extent site
    have q := List.mem_range.mp hi
    change Discv5.Model.NodeCount.X86_64.offsets[site.val]! + i < Discv5.Model.NodeCount.Image.x86_64Bytes.length
    omega)

theorem count_return_outside {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    ∀ site : Fin 31, sitePC initial.rip ⟨58, by decide⟩ ≠
      Discv5.Model.NodeCount.X86_64.sitePC (childPC initial.rip .count) site := by
  intro site eq
  have low := entry.codeBelow
  have caller : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have high : initial.rip.toNat + 449 ≤ 2^64 := entry.codeValid _ caller
  have ret : (sitePC initial.rip ⟨58, by decide⟩).toNat = initial.rip.toNat + 208 := by
    change (initial.rip + 208#64).toNat = _
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  have region : childCode initial .count ∈ codeRegions initial := by simp [codeRegions]
  have bound : ∀ i : Fin 31, Discv5.Model.NodeCount.X86_64.offsets[i.val]! <
      Discv5.Model.NodeCount.Image.x86_64Bytes.length := by decide +kernel
  have inCode : (childCode initial .count).Contains (Discv5.Model.NodeCount.X86_64.sitePC (childPC initial.rip .count) site) := by
    unfold Discv5.Model.NodeCount.X86_64.sitePC
    exact offset_in (entry.codeValid _ region) (bound site)
  rw [← eq] at inCode
  have codeBase : (childPC initial.rip .count).toNat = initial.rip.toNat - 704 := by
    change (initial.rip - 704#64).toNat = _
    rw [BitVec.toNat_sub_of_le (by change 704 ≤ initial.rip.toNat; omega)]
    rfl
  change (childPC initial.rip .count).toNat ≤ (sitePC initial.rip ⟨58, by decide⟩).toNat ∧
    (sitePC initial.rip ⟨58, by decide⟩).toNat < (childPC initial.rip .count).toNat + Discv5.Model.NodeCount.Image.x86_64Bytes.length at inCode
  rw [codeBase, ret] at inCode
  have size : Discv5.Model.NodeCount.Image.x86_64Bytes.length = 99 := by decide +kernel
  omega

theorem count_entry {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs) :
    Discv5.Requirements.NodeCount.X86_64.Entry (countAuthority g) (countCallState initial last) := by
  have regs := count_call_registers entry run equalDone done bucketDone accepted fitsDone
  have regions := count_regions entry run equalDone done bucketDone accepted fitsDone
  have frame := fits_return_frame entry run equalDone done bucketDone accepted fitsDone
  have context := count_context_value entry run equalDone done bucketDone accepted fitsDone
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
  have retInside : (callerCode initial).Contains (sitePC initial.rip ⟨58, by decide⟩) := by
    have h := offset_in (entry.codeValid _ callerMember) (show 208 < 449 by decide)
    simpa [sitePC, offsets, callerCode] using h
  have retPermit := entry.codeGrant _ callerMember _ retInside
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [regs.2.2.2.2]; exact count_image entry run equalDone done bucketDone accepted fitsDone
  · rw [regions.1]; exact entry.codeValid _ countMember
  · rw [regions.1]; exact entry.codeGrant _ countMember
  · exact frame.2.1
  · rw [regions.2.1]; simpa [scratch] using scratchPart.1
  · rw [regions.2.2.1]; exact entry.readValid _ tableMember
  · rw [regions.2.2.2]; exact returnPart.1
  · change ((countCallState initial last).mem.readSize .q ((countCallState initial last).regs.rdi + 8#64)).toNat + _ < _
    rw [regs.1, context]
    have h := entry.stateExtent
    change (stateBase initial).toNat + 2096 < 2^64
    omega
  · change Discv5.Model.NodeCount.X86_64.tableBase (countCallState initial last) ≠ 0#64
    unfold Discv5.Model.NodeCount.X86_64.tableBase
    rw [regs.1]
    change (countCallState initial last).mem.readSize .q (scratchBase initial + 8#64) + 2096#64 ≠ 0#64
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
  · change (countCallState initial last).regs.rsp.toNat % 16 = 8
    rw [regs.2.2.2.1, ← (fits_call_registers entry run equalDone done bucketDone).2.2.2.2.1]
    exact (fits_stack_bounds entry run equalDone done bucketDone).2
  · change last.flags.df = false
    exact direction.trans cleared
  · rw [count_call_return]; exact retPermit.2
  · rw [count_call_return]; exact retPermit.1
  · rw [count_call_return, regs.2.2.2.2]
    exact count_return_outside entry

end Discv5.NodeAdd.X86_64
