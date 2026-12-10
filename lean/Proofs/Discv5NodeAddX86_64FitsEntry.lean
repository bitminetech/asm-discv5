import Proofs.Discv5NodeAddX86_64Scratch

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem fits_regions {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace) :
    Discv5.IPFits.X86_64.callerCode (fitsCallState initial result) = childCode initial .fits ∧
    Discv5.IPFits.X86_64.lanCode (fitsCallState initial result) = lanCode initial ∧
    Discv5.IPFits.X86_64.prefixCode (fitsCallState initial result) = prefixCode initial ∧
    Discv5.IPFits.X86_64.contextLoan (fitsCallState initial result) = ⟨scratchBase initial + 8#64, 8⟩ ∧
    Discv5.IPFits.X86_64.candidateLoan (fitsCallState initial result) = stackSlice initial 80 24 ∧
    Discv5.IPFits.X86_64.policyLoan (fitsCallState initial result) = ⟨stateBase initial + 2056#64, 40⟩ ∧
    Discv5.IPFits.X86_64.tableLoan (fitsCallState initial result) = tableLoan initial ∧
    Discv5.IPFits.X86_64.stack (fitsCallState initial result) = stackSlice initial 192 96 ∧
    Discv5.IPFits.X86_64.returnSlot (fitsCallState initial result) = stackSlice initial 96 8 := by
  have regs := fits_call_registers entry run equalDone done bucketDone
  have state := fits_stateBase entry run equalDone done bucketDone
  simp [Discv5.IPFits.X86_64.callerCode, Discv5.IPFits.X86_64.lanCode,
    Discv5.IPFits.X86_64.prefixCode, Discv5.IPFits.X86_64.contextLoan,
    Discv5.IPFits.X86_64.candidateLoan, Discv5.IPFits.X86_64.policyLoan,
    Discv5.IPFits.X86_64.tableLoan, Discv5.IPFits.X86_64.stack,
    Discv5.IPFits.X86_64.returnSlot, Discv5.IPFits.X86_64.context,
    Discv5.IPFits.X86_64.candidateBase, Discv5.IPFits.X86_64.tableBase,
    Discv5.IPFits.X86_64.slots, Discv5.IPFits.X86_64.stride,
    childCode, childExtent, lanCode, prefixCode, stackSlice, tableLoan, tableBase,
    regs, state, BitVec.sub_sub]
  bv_decide

theorem fits_stack_bounds {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace) :
    96 ≤ (fitsCallState initial result).regs.rsp.toNat ∧
      (fitsCallState initial result).regs.rsp.toNat % 16 = 8 := by
  have sp := (fits_call_registers entry run equalDone done bucketDone).2.2.2.2.1
  have low := entry.stackLower
  rw [sp, BitVec.toNat_sub_of_le (by change 96 ≤ initial.regs.rsp.toNat; omega)]
  have align := entry.stackAlign
  simp only [BitVec.toNat_ofNat] at *
  omega

theorem fits_code_byte {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    {r : Region} (member : r ∈ codeRegions initial) (ne : r ≠ stack initial)
    {p : Address} (inside : r.Contains p) :
    (fitsCallState initial result).mem.read p = initial.mem.read p := by
  apply fits_mem_outside entry run equalDone done bucketDone
  intro hit
  exact entry.stackSeparate r (List.mem_append_right _ member) ne p hit inside

theorem fits_image {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace) :
    Discv5.IPFits.X86_64.ImageLoaded (childPC initial.rip .fits) (fitsCallState initial result).mem := by
  have member : childCode initial .fits ∈ codeRegions initial := by simp [codeRegions]
  have ne : childCode initial .fits ≠ stack initial := by
    intro eq; have h := congrArg Region.size eq
    change Discv5.IPFits.Image.x86_64.length = 192 at h
    simp [Discv5.IPFits.Image.x86_64] at h
  unfold Discv5.IPFits.X86_64.ImageLoaded
  rw [← entry.fitsImage]
  unfold Discv5.IPFits.X86_64.codeBytes
  apply List.map_congr_left
  intro i hi
  rw [fits_code_byte entry run equalDone done bucketDone member ne]
  exact Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (List.mem_range.mp hi)

theorem fits_lan_image {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace) :
    Discv5.IPLAN.X86_64.ImageLoaded (lanCode initial).base (fitsCallState initial result).mem := by
  have member : lanCode initial ∈ codeRegions initial := by simp [codeRegions]
  have ne : lanCode initial ≠ stack initial := by
    intro eq; have h := congrArg Region.size eq
    change Discv5.IPLAN.Image.x86_64.length = 192 at h
    simp [Discv5.IPLAN.Image.x86_64] at h
  unfold Discv5.IPLAN.X86_64.ImageLoaded
  rw [← entry.lanImage]
  unfold Discv5.IPLAN.X86_64.memoryImage
  apply List.map_congr_left
  intro i hi
  rw [fits_code_byte entry run equalDone done bucketDone member ne]
  exact Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (List.mem_range.mp hi)

theorem fits_prefix_image {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace) :
    Discv5.Model.PrefixEqual.X86_64.ImageLoaded (prefixCode initial).base (fitsCallState initial result).mem := by
  have member : prefixCode initial ∈ codeRegions initial := by simp [codeRegions]
  have ne : prefixCode initial ≠ stack initial := by
    intro eq; have h := congrArg Region.size eq
    change Discv5.Model.PrefixEqual.Image.x86_64Bytes.length = 192 at h
    simp [Discv5.Model.PrefixEqual.Image.x86_64Bytes] at h
  intro site
  have loaded := entry.prefixImage site
  rw [← loaded]
  unfold Discv5.Model.PrefixEqual.X86_64.codeBytes
  apply List.map_congr_left
  intro i hi
  rw [fits_code_byte entry run equalDone done bucketDone member ne]
  have extent : ∀ site : Fin 24, Discv5.Model.PrefixEqual.X86_64.offsets[site.val]! +
      Discv5.Model.PrefixEqual.X86_64.instructions[site.val]!.len ≤ Discv5.Model.PrefixEqual.Image.x86_64Bytes.length := by decide +kernel
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (by
    have bound := extent site
    have inside := List.mem_range.mp hi
    change Discv5.Model.PrefixEqual.X86_64.offsets[site.val]! + i < Discv5.Model.PrefixEqual.Image.x86_64Bytes.length
    omega)

theorem stack_slices_separate {g : Grants} {s : Cpu} (entry : Entry g s enr)
    {a b aw bw : Nat} (aBound : a ≤ 192) (bBound : b ≤ 192)
    (separate : b + aw ≤ a) :
    (stackSlice s a aw).Disjoint (stackSlice s b bw) := by
  have lower := entry.stackLower
  have aa : (s.regs.rsp - BitVec.ofNat 64 a).toNat = s.regs.rsp.toNat - a := by
    rw [BitVec.toNat_sub_of_le (by
      change (BitVec.ofNat 64 a).toNat ≤ s.regs.rsp.toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have bb : (s.regs.rsp - BitVec.ofNat 64 b).toNat = s.regs.rsp.toNat - b := by
    rw [BitVec.toNat_sub_of_le (by
      change (BitVec.ofNat 64 b).toNat ≤ s.regs.rsp.toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  intro p left right
  change (s.regs.rsp - BitVec.ofNat 64 a).toNat ≤ p.toNat ∧
    p.toNat < (s.regs.rsp - BitVec.ofNat 64 a).toNat + aw at left
  change (s.regs.rsp - BitVec.ofNat 64 b).toNat ≤ p.toNat ∧
    p.toNat < (s.regs.rsp - BitVec.ofNat 64 b).toNat + bw at right
  rw [aa] at left
  rw [bb] at right
  omega

theorem fits_code_below {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    272 ≤ (childPC initial.rip .fits).toNat := by
  have low := entry.codeBelow
  change 272 ≤ (initial.rip - 320#64).toNat
  rw [BitVec.toNat_sub_of_le (by change 320 ≤ initial.rip.toNat; omega)]
  change 272 ≤ initial.rip.toNat - 320
  omega

theorem fits_return_inside {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    (callerCode initial).Contains (sitePC initial.rip ⟨52, by decide⟩) := by
  have member : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have h := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (show 183 < 449 by decide)
  simpa [sitePC, offsets, callerCode] using h

theorem fits_return_separate {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    ¬(childCode initial .fits).Contains (sitePC initial.rip ⟨52, by decide⟩) ∧
    ¬(lanCode initial).Contains (sitePC initial.rip ⟨52, by decide⟩) ∧
    ¬(prefixCode initial).Contains (sitePC initial.rip ⟨52, by decide⟩) := by
  have low := entry.codeBelow
  have caller : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have high : initial.rip.toNat + 449 ≤ 2^64 := entry.codeValid _ caller
  have ret : (sitePC initial.rip ⟨52, by decide⟩).toNat = initial.rip.toNat + 183 := by
    change (initial.rip + 183#64).toNat = _
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  have fits : (childPC initial.rip .fits).toNat = initial.rip.toNat - 320 := by
    change (initial.rip - 320#64).toNat = _
    rw [BitVec.toNat_sub_of_le (by change 320 ≤ initial.rip.toNat; omega)]
    rfl
  have lan : (lanCode initial).base.toNat = initial.rip.toNat - 592 := by
    change ((initial.rip - 320#64) - 272#64).toNat = _
    rw [BitVec.sub_sub, BitVec.toNat_sub_of_le (by change 592 ≤ initial.rip.toNat; omega)]
    rfl
  have prefixBase : (prefixCode initial).base.toNat = initial.rip.toNat - 400 := by
    change ((initial.rip - 320#64) - 80#64).toNat = _
    rw [BitVec.sub_sub, BitVec.toNat_sub_of_le (by change 400 ≤ initial.rip.toNat; omega)]
    rfl
  have fitsSize : Discv5.IPFits.Image.x86_64.length ≤ 320 := by decide +kernel
  have lanSize : Discv5.IPLAN.Image.x86_64.length ≤ 592 := by decide +kernel
  have prefixSize : Discv5.Model.PrefixEqual.Image.x86_64Bytes.length ≤ 400 := by decide +kernel
  constructor
  · intro hit
    change (childPC initial.rip .fits).toNat ≤ _ ∧ _ < (childPC initial.rip .fits).toNat + Discv5.IPFits.Image.x86_64.length at hit
    rw [fits, ret] at hit
    omega
  constructor
  · intro hit
    change (lanCode initial).base.toNat ≤ _ ∧ _ < (lanCode initial).base.toNat + Discv5.IPLAN.Image.x86_64.length at hit
    rw [lan, ret] at hit
    omega
  · intro hit
    change (prefixCode initial).base.toNat ≤ _ ∧ _ < (prefixCode initial).base.toNat + Discv5.Model.PrefixEqual.Image.x86_64Bytes.length at hit
    rw [prefixBase, ret] at hit
    omega

theorem fits_prefix_bound {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace) :
    (Discv5.IPFits.X86_64.policy (fitsCallState initial result)).prefix
      (Discv5.IPFits.X86_64.candidate (fitsCallState initial result)) ≤ 128 := by
  rw [fits_policy entry run equalDone done bucketDone]
  unfold Discv5.IPFits.Policy.prefix
  split
  · have := entry.prefix4; omega
  · exact entry.prefix6

theorem fits_call_live {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace) :
    (fitsCallState initial result).ms = none ∧ (fitsCallState initial result).flags.df = false := by
  have abi := X86_64.discv5_bucket.equal.abi (bucketAuthority g) _ _ _ (bucket_entry entry run equalDone done) bucketDone
  have direction := congrArg (fun c : Cpu => c.flags.df) abi.2.2.2
  change result.flags.df = found.flags.df at direction
  have before := (bucket_call_live entry run equalDone done).2
  change found.flags.df = false at before
  constructor
  · exact abi.2.1
  · change result.flags.df = false
    exact direction.trans before

end Discv5.NodeAdd.X86_64
