import Proofs.Discv5NodeAddX86_64Known

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

theorem refresh_code_byte {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    {r : Region} (member : r ∈ codeRegions initial) (ne : r ≠ stack initial)
    {p : Address} (inside : r.Contains p) :
    (refreshFitsCall initial found).mem.read p = initial.mem.read p := by
  apply refresh_fits_mem_outside entry run equalDone done
  intro hit
  exact entry.stackSeparate r (List.mem_append_right _ member) ne p hit inside

theorem refresh_image {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    Discv5.IPFits.X86_64.ImageLoaded (childPC initial.rip .fits) (refreshFitsCall initial found).mem := by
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
  rw [refresh_code_byte entry run equalDone done member ne]
  exact Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (List.mem_range.mp hi)

theorem refresh_lan_image {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    Discv5.IPLAN.X86_64.ImageLoaded (lanCode initial).base (refreshFitsCall initial found).mem := by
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
  rw [refresh_code_byte entry run equalDone done member ne]
  exact Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (List.mem_range.mp hi)

theorem refresh_prefix_image {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    Discv5.Model.PrefixEqual.X86_64.ImageLoaded (prefixCode initial).base (refreshFitsCall initial found).mem := by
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
  rw [refresh_code_byte entry run equalDone done member ne]
  have extent : ∀ site : Fin 24, Discv5.Model.PrefixEqual.X86_64.offsets[site.val]! +
      Discv5.Model.PrefixEqual.X86_64.instructions[site.val]!.len ≤ Discv5.Model.PrefixEqual.Image.x86_64Bytes.length := by decide +kernel
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (by
    have bound := extent site
    have inside := List.mem_range.mp hi
    change Discv5.Model.PrefixEqual.X86_64.offsets[site.val]! + i < Discv5.Model.PrefixEqual.Image.x86_64Bytes.length
    omega)


theorem refresh_fits_family {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64) :
    (Discv5.IPFits.X86_64.candidate (refreshFitsCall initial found)).family = 4 ∨
      (Discv5.IPFits.X86_64.candidate (refreshFitsCall initial found)).family = 6 := by
  let p := initial.regs.rsp - 88#64
  have same : (refreshFitsCall initial found).mem.readSize .q (p + 8#64) =
      child.mem.readSize .q (p + 8#64) := by
    apply Discv5.Bucket.X86_64.read_word_unchanged
    intro i hi
    apply refresh_fits_scratch entry run equalDone done
    have pos := Discv5.Bucket.X86_64.offset_in
      (stack_slice_nat entry (offset := 88) (width := 32) (by omega) (by omega)).1 (show 8+i < 32 by omega)
    simpa [stackSlice, p, BitVec.add_assoc, ← BitVec.ofNat_add] using pos
  have endpoint := congrArg (fun x : BitVec 64 × Discv5.ENREndpoint.Endpoint => x.2.family) run.2.2.2.2
  rw [endpoint_fields entry] at endpoint
  change child.mem.readSize .q ((Discv5.ENREndpoint.X86_64.destination (endpointCallState initial)) + 8#64) = _ at endpoint
  rw [show Discv5.ENREndpoint.X86_64.destination (endpointCallState initial) = p from (endpoint_call_registers initial).2.1] at endpoint
  change (refreshFitsCall initial found).mem.readSize .q ((refreshFitsCall initial found).regs.rsi + 8#64) = 4 ∨
    (refreshFitsCall initial found).mem.readSize .q ((refreshFitsCall initial found).regs.rsi + 8#64) = 6
  rw [(refresh_fits_registers entry run equalDone done).2.1, same, endpoint]
  let r := Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial)
  change (Discv5.ENREndpoint.reference r).2.family = 4 ∨ (Discv5.ENREndpoint.reference r).2.family = 6
  change (Discv5.ENREndpoint.reference r).1 ≠ 0#64 at accepted
  cases h4 : Discv5.ENREndpoint.accepts4 r <;> cases h6 : Discv5.ENREndpoint.accepts6 r <;>
    simp [Discv5.ENREndpoint.reference, h4, h6] at accepted ⊢

theorem refresh_fits_policy {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    Discv5.IPFits.X86_64.policy (refreshFitsCall initial found) = (view initial).policy := by
  have word (off : Nat) (fit : off+8 ≤ 2096) :
      (refreshFitsCall initial found).mem.readSize .q (stateBase initial + BitVec.ofNat 64 off) =
        initial.mem.readSize .q (stateBase initial + BitVec.ofNat 64 off) := by
    apply Discv5.Bucket.X86_64.read_word_unchanged
    intro i hi
    apply refresh_fits_mem_outside entry run equalDone done
    intro hit
    have member : stateHeader initial ∈ readRegions initial := by simp [readRegions]
    have ne : stateHeader initial ≠ stack initial := by
      intro eq; have h := congrArg Region.size eq; change 2096 = 192 at h; omega
    apply entry.stackSeparate (stateHeader initial) (List.mem_append_left _ member) ne _ hit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) (show off+i < 2096 by omega)
  unfold Discv5.IPFits.X86_64.policy
  rw [refresh_fits_state entry run equalDone done]
  change (⟨(refreshFitsCall initial found).mem.readSize .q (stateBase initial+BitVec.ofNat 64 2064),
    (refreshFitsCall initial found).mem.readSize .q (stateBase initial+BitVec.ofNat 64 2056),
    (refreshFitsCall initial found).mem.readSize .q (stateBase initial+BitVec.ofNat 64 2072),
    (refreshFitsCall initial found).mem.readSize .q (stateBase initial+BitVec.ofNat 64 2080),
    (refreshFitsCall initial found).mem.readSize .q (stateBase initial+BitVec.ofNat 64 2088) != 0⟩ : Discv5.IPFits.Policy) = _
  rw [word 2064 (by decide), word 2056 (by decide), word 2072 (by decide), word 2080 (by decide), word 2088 (by decide)]
  rfl

theorem refresh_fits_prefix_bound {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    (Discv5.IPFits.X86_64.policy (refreshFitsCall initial found)).prefix
      (Discv5.IPFits.X86_64.candidate (refreshFitsCall initial found)) ≤ 128 := by
  rw [refresh_fits_policy entry run equalDone done]
  unfold Discv5.IPFits.Policy.prefix
  split
  · have := entry.prefix4; omega
  · exact entry.prefix6


theorem refresh_return_inside {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    (callerCode initial).Contains (sitePC initial.rip ⟨38, by decide⟩) := by
  have member : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have h := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (show 132 < 449 by decide)
  simpa [sitePC, offsets, callerCode] using h

theorem refresh_return_separate {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    ¬(childCode initial .fits).Contains (sitePC initial.rip ⟨38, by decide⟩) ∧
    ¬(lanCode initial).Contains (sitePC initial.rip ⟨38, by decide⟩) ∧
    ¬(prefixCode initial).Contains (sitePC initial.rip ⟨38, by decide⟩) := by
  have low := entry.codeBelow
  have caller : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have high : initial.rip.toNat + 449 ≤ 2^64 := entry.codeValid _ caller
  have ret : (sitePC initial.rip ⟨38, by decide⟩).toNat = initial.rip.toNat + 132 := by
    change (initial.rip + 132#64).toNat = _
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


theorem refresh_fits_live {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events) :
    (refreshFitsCall initial found).ms = none ∧ (refreshFitsCall initial found).flags.df = false := by
  have abi := X86_64.discv5_node_find.equal.abi (findAuthority g) _ _ _ (find_entry entry run equalDone) done
  have running : found.ms = none := abi.2.2.2.2.2.2.2.2.1.trans (find_entry entry run equalDone).running
  have direction : found.flags.df = false := abi.2.2.2.2.2.2.2.2.2.1.trans (find_call_direction entry run equalDone)
  exact ⟨running, direction⟩

theorem refresh_fits_entry {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64) :
    Discv5.IPFits.X86_64.Entry (fitsAuthority g) (refreshFitsCall initial found) := by
  have reg := refresh_fits_regions entry run equalDone done
  have regs := refresh_fits_registers entry run equalDone done
  have live := refresh_fits_live entry run equalDone done
  have bounds := refresh_fits_stack_bounds entry run equalDone done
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
  have retPermit := entry.codeGrant _ callerMember _ (refresh_return_inside entry)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact live.1
  · rw [regs.2.2.2.2.2]; exact refresh_image entry run equalDone done
  · rw [regs.2.2.2.2.2]; exact refresh_lan_image entry run equalDone done
  · rw [regs.2.2.2.2.2]; exact refresh_prefix_image entry run equalDone done
  · rw [regs.2.2.2.2.2]; exact fits_code_below entry
  · rw [reg.1]; exact entry.codeValid _ fitMember
  · rw [regs.1]; have h := entry.readValid _ scratchMember; change (scratchBase initial).toNat + 32 ≤ 2^64 at h; omega
  · unfold Discv5.IPFits.X86_64.candidateBase
    rw [regs.2.1]; exact (stack_slice_nat entry (offset := 88) (width := 32) (by omega) (by omega)).1
  · rw [refresh_fits_state entry run equalDone done]; exact entry.stateExtent
  · exact refresh_fits_family entry run equalDone done accepted
  · exact refresh_fits_prefix_bound entry run equalDone done
  · exact bounds.1
  · exact bounds.2
  · exact live.2
  · rw [reg.2.2.2.2.2.2.2.2]; exact returnPart.1
  · rw [regs.2.2.2.2.1, ← (bucket_call_registers entry run equalDone done).2.2.1]
    exact (bucket_stack_canonical entry run equalDone done).2
  · rw [refresh_fits_return]; exact retPermit.2
  · rw [refresh_fits_return]; exact retPermit.1
  · rw [refresh_fits_return]
    simp only [Discv5.IPFits.X86_64.codeLoans, List.mem_cons, List.not_mem_nil, or_false]
    rw [reg.1, reg.2.1, reg.2.2.1]
    intro r member
    rcases member with rfl | rfl | rfl
    · exact (refresh_return_separate entry).1
    · exact (refresh_return_separate entry).2.1
    · exact (refresh_return_separate entry).2.2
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

theorem refresh_fits_completed {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64) :
    ∃ last fitsTrace,
      Discv5.IPFits.X86_64.Completed (refreshFitsCall initial found) last fitsTrace ∧
      fitsTrace.length ≤ 236 * Discv5.IPFits.X86_64.slots + 100 ∧
      last.regs.rax = Discv5.IPFits.X86_64.result (refreshFitsCall initial found) ∧
      last.rip = sitePC initial.rip ⟨38, by decide⟩ ∧ last.ms = none ∧
      last.regs.rsp = initial.regs.rsp - 88#64 ∧
      (∀ event ∈ fitsTrace, Discv5.IPFits.X86_64.Granted (fitsAuthority g) (refreshFitsCall initial found) event) ∧
      (∀ p, ¬(stackSlice initial 192 96).Contains p →
        last.mem.read p = (refreshFitsCall initial found).mem.read p) := by
  have childEntry := refresh_fits_entry entry run equalDone done accepted
  obtain ⟨last,fitsTrace,complete,bound,_,_⟩ := X86_64.discv5_ip_fits.equal.termination (fitsAuthority g) _ childEntry
  have value := X86_64.discv5_ip_fits.equal.reference (fitsAuthority g) _ _ _ childEntry complete
  have abi := X86_64.discv5_ip_fits.equal.abi (fitsAuthority g) _ _ _ childEntry complete
  have safety := X86_64.discv5_ip_fits.equal.memorySafety (fitsAuthority g) _ _ _ childEntry complete
  have sp : last.regs.rsp = initial.regs.rsp - 88#64 := by
    rw [abi.2.1, (refresh_fits_registers entry run equalDone done).2.2.2.2.1]
    bv_decide
  exact ⟨last,fitsTrace,complete,bound,value,abi.1.trans (refresh_fits_return initial found),abi.2.2.1,sp,
    safety.1, by simpa [Discv5.IPFits.X86_64.PrivateFrame, (refresh_fits_regions entry run equalDone done).2.2.2.2.2.2.2.1] using safety.2⟩

theorem native_refresh_fits_completed {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64) :
    ∃ last childTrace parentTrace,
      Discv5.IPFits.X86_64.Completed (refreshFitsCall initial found) last childTrace ∧
      Replay initial.rip (continuation initial) (refreshFitsCall initial found) parentTrace last ∧
      parentTrace.length = childTrace.length ∧
      parentTrace.length ≤ 236 * Discv5.IPFits.X86_64.slots + 100 ∧
      last.regs.rax = Discv5.IPFits.X86_64.result (refreshFitsCall initial found) ∧
      last.rip = sitePC initial.rip ⟨38, by decide⟩ ∧ last.ms = none ∧
      last.regs.rsp = initial.regs.rsp - 88#64 ∧
      (∀ p, ¬(stack initial).Contains p → last.mem.read p = initial.mem.read p) := by
  obtain ⟨last, childTrace, complete, bound, value, pc, live, sp, grants, stable⟩ :=
    refresh_fits_completed entry run equalDone done accepted
  have base := (refresh_fits_registers entry run equalDone done).2.2.2.2.2
  have path : Discv5.IPFits.X86_64.Replay (childPC initial.rip .fits)
      (Discv5.IPFits.X86_64.returnPC (refreshFitsCall initial found))
      (refreshFitsCall initial found) childTrace last := by
    simpa only [← base] using complete.1
  obtain ⟨parentTrace, lifted, length⟩ := inline_fits entry path
  have frame : ∀ p, ¬(stack initial).Contains p → last.mem.read p = initial.mem.read p := by
    intro p outside
    rw [stable p (by intro hit; exact outside ((stack_slice_nat entry (offset := 192) (width := 96) (by omega) (by omega)).2 p hit))]
    exact refresh_fits_mem_outside entry run equalDone done outside
  exact ⟨last,childTrace,parentTrace,complete,lifted,length,length ▸ bound,value,pc,live,sp,frame⟩

theorem refresh_return_frame {g : Grants} {initial child final found last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (refreshFitsCall initial found) last fs) :
    last.rip = sitePC initial.rip ⟨38, by decide⟩ ∧ last.ms = none ∧
    last.regs.rsp = initial.regs.rsp - 88#64 ∧
    (∀ p, ¬(stack initial).Contains p → last.mem.read p = initial.mem.read p) := by
  have childEntry := refresh_fits_entry entry run equalDone done accepted
  have abi := X86_64.discv5_ip_fits.equal.abi (fitsAuthority g) _ _ _ childEntry fitsDone
  have stable := (X86_64.discv5_ip_fits.equal.memorySafety (fitsAuthority g) _ _ _ childEntry fitsDone).2
  refine ⟨abi.1.trans (refresh_fits_return initial found), abi.2.2.1, ?_, ?_⟩
  · rw [abi.2.1, (refresh_fits_registers entry run equalDone done).2.2.2.2.1]
    bv_decide
  · intro p outside
    rw [stable p (by
      rw [(refresh_fits_regions entry run equalDone done).2.2.2.2.2.2.2.1]
      intro hit
      exact outside ((stack_slice_nat entry (offset := 192) (width := 96) (by omega) (by omega)).2 p hit))]
    exact refresh_fits_mem_outside entry run equalDone done outside

theorem refresh_return_cursor {g : Grants} {initial child final found last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (refreshFitsCall initial found) last fs) :
    Cursor initial ⟨38, by decide⟩ last := by
  have frame := refresh_return_frame entry run equalDone done accepted fitsDone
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


def refreshResultMove (initial last : Cpu) := movePC last .rcx last.regs.rax (sitePC initial.rip ⟨39, by decide⟩)
def refreshResultSlot (initial last : Cpu) := movePC (refreshResultMove initial last) .rax
  (refreshResultMove initial last).regs.r12 (sitePC initial.rip ⟨40, by decide⟩)
def refreshResultTest (initial last : Cpu) := testRegister (refreshResultSlot initial last) .rcx (sitePC initial.rip ⟨41, by decide⟩)

theorem refresh_result_test {g : Grants} {initial child final found last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (refreshFitsCall initial found) last fs) :
    ∃ trace, Replay initial.rip (continuation initial) last trace (refreshResultTest initial last) ∧
      Cursor initial ⟨41, by decide⟩ (refreshResultTest initial last) ∧
      (refreshResultTest initial last).flags.zf = (last.regs.rax == 0#64) ∧ trace.length = 3 := by
  have start := refresh_return_cursor entry run equalDone done accepted fitsDone
  obtain ⟨a, ac⟩ := start.moveAt (j := ⟨39, by decide⟩) entry .rcx .rax 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨39, by decide⟩ (refreshResultMove initial last) at ac
  obtain ⟨b, bc⟩ := ac.moveAt (j := ⟨40, by decide⟩) entry .rax .r12 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨40, by decide⟩ (refreshResultSlot initial last) at bc
  obtain ⟨c, cc, flag⟩ := bc.testRegisterAt (j := ⟨41, by decide⟩) entry .rcx (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨41, by decide⟩ (refreshResultTest initial last) at cc
  refine ⟨_, (a.append b).append c, cc, ?_, by simp⟩
  simpa [refreshResultSlot, refreshResultMove, movePC, Regs.get, Regs.set] using flag

theorem refresh_result_decision {g : Grants} {initial child final found last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (refreshFitsCall initial found) last fs) :
    let tested := refreshResultTest initial last
    if last.regs.rax = 0#64 then
      ∃ trace, Replay initial.rip (continuation initial) last trace (tested.setRip (sitePC initial.rip ⟨109, by decide⟩)) ∧
        Cursor initial ⟨109, by decide⟩ (tested.setRip (sitePC initial.rip ⟨109, by decide⟩)) ∧ trace.length = 4
    else
      ∃ trace, Replay initial.rip (continuation initial) last trace (tested.setRip (sitePC initial.rip ⟨42, by decide⟩)) ∧
        Cursor initial ⟨42, by decide⟩ (tested.setRip (sitePC initial.rip ⟨42, by decide⟩)) ∧ trace.length = 4 := by
  obtain ⟨_, before, cursor, flag, count⟩ := refresh_result_test entry run equalDone done accepted fitsDone
  dsimp only
  by_cases zero : last.regs.rax = 0#64
  · simp only [zero, if_pos]
    have test : Cc.e.eval (refreshResultTest initial last).flags = true := by
      change (refreshResultTest initial last).flags.zf = true
      rw [flag]; simp [zero]
    obtain ⟨path, finish⟩ := cursor.branchAt (j := ⟨109, by decide⟩) entry .e 287 true 6
      (by decide +kernel) test (by decide +kernel)
    exact ⟨_, before.append path, finish, by simp [count]⟩
  · simp only [zero, if_false]
    have test : Cc.e.eval (refreshResultTest initial last).flags = false := by
      change (refreshResultTest initial last).flags.zf = false
      rw [flag]; simp [zero]
    obtain ⟨path, finish⟩ := cursor.branchAt (j := ⟨42, by decide⟩) entry .e 287 false 6
      (by decide +kernel) test (by decide +kernel)
    exact ⟨_, before.append path, finish, by simp [count]⟩

theorem refresh_enter_copy {g : Grants} {initial child final found last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (refreshFitsCall initial found) last fs)
    (allowed : last.regs.rax ≠ 0#64) :
    ∃ trace, Replay initial.rip (continuation initial) last trace
      ((refreshResultTest initial last).setRip (sitePC initial.rip ⟨88, by decide⟩)) ∧
      Cursor initial ⟨88, by decide⟩ ((refreshResultTest initial last).setRip (sitePC initial.rip ⟨88, by decide⟩)) ∧ trace.length = 5 := by
  have branch := refresh_result_decision entry run equalDone done accepted fitsDone
  dsimp only at branch
  simp only [allowed, if_false] at branch
  obtain ⟨before, path, cursor, count⟩ := branch
  let s := (refreshResultTest initial last).setRip (sitePC initial.rip ⟨42, by decide⟩)
  have effect : step (instructionAt ⟨42, by decide⟩) s = s.setRip (sitePC initial.rip ⟨88, by decide⟩) := by
    change step ⟨.jmp (.rel 185), 5⟩ s = _
    have edge : s.rip + 5#64 + (185 : Address) = sitePC initial.rip ⟨88, by decide⟩ := by
      rw [cursor.pc, BitVec.add_assoc, site_add _ ⟨42, by decide⟩ ⟨88, by decide⟩ (5#64 + (185 : Address)) (by decide +kernel)]
    have live : s.ms = none := cursor.live
    have can : canonical (s.rip + 5#64 + (185 : Address)) = true := by
      rw [edge]; exact site_canonical entry _
    rw [step_jmp_rel 185 live can, edge]
    rfl
  have obs : observe s (instructionAt ⟨42, by decide⟩) = event initial.rip ⟨42, by decide⟩ := by
    change (⟨s.rip, 5, none, none⟩ : Access) = _
    unfold event
    rw [cursor.pc]
    rfl
  have jump := cursor.instruction entry effect obs
  have finish : Cursor initial ⟨88, by decide⟩ (s.setRip (sitePC initial.rip ⟨88, by decide⟩)) := ⟨rfl, cursor.live, cursor.image⟩
  exact ⟨_, path.append jump, finish, by simp [count]⟩

end Discv5.NodeAdd.X86_64
