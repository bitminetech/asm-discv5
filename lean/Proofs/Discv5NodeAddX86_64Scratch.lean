import Proofs.Discv5NodeAddX86_64FitsPrepare

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem scratch_disjoint {g : Grants} {s : Cpu} (entry : Entry g s enr)
    {p : BitVec 64} (hp : (stackSlice s 88 32).Contains p) :
    ¬(stackSlice s 160 64).Contains p ∧ ¬(stackSlice s 96 8).Contains p := by
  have lower := entry.stackLower
  have a : (s.regs.rsp - 88#64).toNat = s.regs.rsp.toNat - 88 := by
    rw [BitVec.toNat_sub_of_le (by change 88 ≤ s.regs.rsp.toNat; omega)]; rfl
  have b : (s.regs.rsp - 160#64).toNat = s.regs.rsp.toNat - 160 := by
    rw [BitVec.toNat_sub_of_le (by change 160 ≤ s.regs.rsp.toNat; omega)]; rfl
  have c : (s.regs.rsp - 96#64).toNat = s.regs.rsp.toNat - 96 := by
    rw [BitVec.toNat_sub_of_le (by change 96 ≤ s.regs.rsp.toNat; omega)]; rfl
  change (s.regs.rsp - 88#64).toNat ≤ p.toNat ∧ p.toNat < (s.regs.rsp - 88#64).toNat + 32 at hp
  change ¬((s.regs.rsp - 160#64).toNat ≤ p.toNat ∧ p.toNat < (s.regs.rsp - 160#64).toNat + 64) ∧
    ¬((s.regs.rsp - 96#64).toNat ≤ p.toNat ∧ p.toNat < (s.regs.rsp - 96#64).toNat + 8)
  rw [a] at hp
  rw [b, c]
  omega

theorem scratch_write {g : Grants} {s : Cpu} (entry : Entry g s enr)
    {p : Address} (hp : (stackSlice s 88 32).Contains p) (m : Mem) (v : BitVec 64) :
    (m.writeN (s.regs.rsp - 96#64) v 8).read p = m.read p := by
  apply Discv5.Bucket.X86_64.writeN_outside
  intro j hj eq
  apply (scratch_disjoint entry hp).2
  have h := Discv5.Bucket.X86_64.offset_in
    (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).1 hj
  simpa [stackSlice] using eq ▸ h

theorem bucket_preserves_scratch {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    {p : Address} (hp : (stackSlice initial 88 32).Contains p) :
    result.mem.read p = child.mem.read p := by
  have bucketStable := (X86_64.discv5_bucket.equal.memorySafety (bucketAuthority g) _ _ _
    (bucket_entry entry run equalDone done) bucketDone).2
  have findStable := (X86_64.discv5_node_find.equal.memorySafety (findAuthority g) _ _ _
    (find_entry entry run equalDone) done).2
  have equalStable := ((X86_64.discv5_equal.equal.memorySafety (equalAuthority g) _
    (equal_entry entry run)).1 final sites equalDone.1).1
  rw [bucketStable p (by rw [(bucket_regions entry run equalDone done).2.2.2.2.1]; exact (scratch_disjoint entry hp).1)]
  change ((found.mem.writeSize .q ((bucketArg2 initial found).regs.rsp - 8#64) _).read p) = _
  have sp : (bucketArg2 initial found).regs.rsp = initial.regs.rsp - 88#64 :=
    (find_result_frame entry run equalDone done).2.1
  rw [sp, BitVec.sub_sub]
  change ((found.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [scratch_write entry hp]
  rw [findStable p (by rw [(find_regions entry run equalDone).2.2.2.2.2.1]; exact (scratch_disjoint entry hp).1)]
  change ((final.mem.writeSize .q ((findArg2 initial final).regs.rsp - 8#64) _).read p) = _
  have sp' : (findArg2 initial final).regs.rsp = initial.regs.rsp - 88#64 := by
    change final.regs.rsp = _
    exact equal_return_stack entry run equalDone
  rw [sp', BitVec.sub_sub]
  change ((final.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [scratch_write entry hp, equalStable]
  change ((child.mem.writeSize .q ((equalArg4 initial child).regs.rsp - 8#64) _).read p) = _
  rw [(equal_arguments entry run).2.2.2, BitVec.sub_sub]
  change ((child.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  exact scratch_write entry hp _ _

def fitsCallState (initial result : Cpu) : Cpu :=
  ((fitsArg5 initial result).push .q (sitePC initial.rip ⟨52, by decide⟩)).setRip (childPC initial.rip .fits)

theorem fits_target (base : Val) :
    sitePC base ⟨51, by decide⟩ + 5#64 + (-503 : Val) = childPC base .fits := by
  simp [sitePC, offsets, childPC, childOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem native_fits_call {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace) :
    Replay initial.rip (continuation initial) (fitsArg5 initial result)
      [observe (fitsArg5 initial result) (instructionAt ⟨51, by decide⟩)] (fitsCallState initial result) := by
  let i : Site := ⟨51, by decide⟩
  obtain ⟨_, _, start, _⟩ := fits_prepare entry run equalDone done bucketDone
  have codeMember : childCode initial .fits ∈ codeRegions initial := by simp [codeRegions]
  have position : (childCode initial .fits).Contains (childPC initial.rip .fits) := by
    have pos := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ codeMember) (show 0 < childExtent .fits by decide +kernel)
    simpa [childCode] using pos
  have targetCanonical : canonical (childPC initial.rip .fits) = true :=
    (entry.codeGrant _ codeMember _ position).2
  have effect : step (instructionAt i) (fitsArg5 initial result) = fitsCallState initial result := by
    change step ⟨.call (.rel (-503)), 5⟩ (fitsArg5 initial result) = _
    have can : canonical ((fitsArg5 initial result).rip + 5#64 + (-503 : Val)) = true := by
      rw [start.pc, fits_target]
      exact targetCanonical
    rw [Discv5.Bucket.X86_64.call_effect _ _ start.live can, start.pc, fits_target]
    have next : sitePC initial.rip ⟨51, by decide⟩ + 5#64 = sitePC initial.rip ⟨52, by decide⟩ := by
      apply site_add
      decide +kernel
    rw [next]
    rfl
  exact start.instruction entry effect rfl

theorem fits_call_registers {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace) :
    (fitsCallState initial result).regs.rdi = scratchBase initial ∧
    (fitsCallState initial result).regs.rsi = initial.regs.rsp - 88#64 ∧
    (fitsCallState initial result).regs.rdx = result.regs.rax ∧
    (fitsCallState initial result).regs.rcx = 0 ∧
    (fitsCallState initial result).regs.rsp = initial.regs.rsp - 96#64 ∧
    (fitsCallState initial result).rip = childPC initial.rip .fits := by
  have sp := (bucket_result_frame entry run equalDone done bucketDone).2.2.1
  have regs := bucket_return_registers entry run equalDone done bucketDone
  simp [fitsCallState, fitsArg5, fitsArg4, fitsArg3, fitsArg2, fitsArg1, zeroRegister, movePC,
    Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView_q,
    sp, regs.1, BitVec.sub_sub]

theorem fits_call_return (initial result : Cpu) :
    Discv5.IPFits.X86_64.returnPC (fitsCallState initial result) = sitePC initial.rip ⟨52, by decide⟩ := by
  unfold Discv5.IPFits.X86_64.returnPC fitsCallState
  change (((fitsArg5 initial result).mem.writeSize .q ((fitsArg5 initial result).regs.rsp - 8#64)
    (sitePC initial.rip ⟨52, by decide⟩)).readSize .q ((fitsArg5 initial result).regs.rsp - 8#64)) = _
  exact Discv5.Bucket.X86_64.read_write_word _ _ _

theorem fits_mem_outside {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    {p : Address} (outside : ¬(stack initial).Contains p) :
    (fitsCallState initial result).mem.read p = initial.mem.read p := by
  change (((fitsArg5 initial result).mem.writeSize .q ((fitsArg5 initial result).regs.rsp - 8#64) _).read p) = _
  have sp : (fitsArg5 initial result).regs.rsp = initial.regs.rsp - 88#64 := by
    change result.regs.rsp = _
    exact (bucket_result_frame entry run equalDone done bucketDone).2.2.1
  rw [sp, BitVec.sub_sub]
  change ((result.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [Discv5.Bucket.X86_64.writeN_outside]
  · exact (bucket_result_frame entry run equalDone done bucketDone).2.2.2 p outside
  · intro j hj eq
    apply outside
    have h := Discv5.Bucket.X86_64.offset_in
      (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).1 hj
    exact (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).2 _ (by
      simpa [stackSlice] using eq ▸ h)

theorem fits_mem_scratch {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    {p : Address} (hp : (stackSlice initial 88 32).Contains p) :
    (fitsCallState initial result).mem.read p = child.mem.read p := by
  change (((fitsArg5 initial result).mem.writeSize .q ((fitsArg5 initial result).regs.rsp - 8#64) _).read p) = _
  have sp : (fitsArg5 initial result).regs.rsp = initial.regs.rsp - 88#64 := by
    change result.regs.rsp = _
    exact (bucket_result_frame entry run equalDone done bucketDone).2.2.1
  rw [sp, BitVec.sub_sub]
  change ((result.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [scratch_write entry hp]
  exact bucket_preserves_scratch entry run equalDone done bucketDone hp

theorem fits_family {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64) :
    (Discv5.IPFits.X86_64.candidate (fitsCallState initial result)).family = 4 ∨
      (Discv5.IPFits.X86_64.candidate (fitsCallState initial result)).family = 6 := by
  let p := initial.regs.rsp - 88#64
  have same : (fitsCallState initial result).mem.readSize .q (p + 8#64) =
      child.mem.readSize .q (p + 8#64) := by
    apply Discv5.Bucket.X86_64.read_word_unchanged
    intro i hi
    apply fits_mem_scratch entry run equalDone done bucketDone
    have pos := Discv5.Bucket.X86_64.offset_in
      (stack_slice_nat entry (offset := 88) (width := 32) (by omega) (by omega)).1 (show 8+i < 32 by omega)
    simpa [stackSlice, p, BitVec.add_assoc, ← BitVec.ofNat_add] using pos
  have endpoint := congrArg (fun x : BitVec 64 × Discv5.ENREndpoint.Endpoint => x.2.family) run.2.2.2.2
  rw [endpoint_fields entry] at endpoint
  change child.mem.readSize .q ((Discv5.ENREndpoint.X86_64.destination (endpointCallState initial)) + 8#64) = _ at endpoint
  rw [show Discv5.ENREndpoint.X86_64.destination (endpointCallState initial) = p from (endpoint_call_registers initial).2.1] at endpoint
  change (fitsCallState initial result).mem.readSize .q ((fitsCallState initial result).regs.rsi + 8#64) = 4 ∨
    (fitsCallState initial result).mem.readSize .q ((fitsCallState initial result).regs.rsi + 8#64) = 6
  rw [(fits_call_registers entry run equalDone done bucketDone).2.1, same, endpoint]
  let r := Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial)
  change (Discv5.ENREndpoint.reference r).2.family = 4 ∨ (Discv5.ENREndpoint.reference r).2.family = 6
  change (Discv5.ENREndpoint.reference r).1 ≠ 0#64 at accepted
  cases h4 : Discv5.ENREndpoint.accepts4 r <;> cases h6 : Discv5.ENREndpoint.accepts6 r <;>
    simp [Discv5.ENREndpoint.reference, h4, h6] at accepted ⊢

theorem fits_stateBase {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace) :
    Discv5.IPFits.X86_64.stateBase (fitsCallState initial result) = stateBase initial := by
  unfold Discv5.IPFits.X86_64.stateBase Discv5.IPFits.X86_64.context
  rw [(fits_call_registers entry run equalDone done bucketDone).1]
  unfold stateBase
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro i hi
  apply fits_mem_outside entry run equalDone done bucketDone
  intro hit
  have member : scratch initial ∈ readRegions initial := by simp [readRegions]
  have ne : scratch initial ≠ stack initial := by
    intro eq; have h := congrArg Region.size eq; change 32 = 192 at h; omega
  apply entry.stackSeparate (scratch initial) (List.mem_append_left _ member) ne _ hit
  change (scratch initial).Contains (scratchBase initial + BitVec.ofNat 64 8 + BitVec.ofNat 64 i)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) (show 8+i < 32 by omega)

theorem fits_policy {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace) :
    Discv5.IPFits.X86_64.policy (fitsCallState initial result) = (view initial).policy := by
  have word (off : Nat) (fit : off+8 ≤ 2096) :
      (fitsCallState initial result).mem.readSize .q (stateBase initial + BitVec.ofNat 64 off) =
        initial.mem.readSize .q (stateBase initial + BitVec.ofNat 64 off) := by
    apply Discv5.Bucket.X86_64.read_word_unchanged
    intro i hi
    apply fits_mem_outside entry run equalDone done bucketDone
    intro hit
    have member : stateHeader initial ∈ readRegions initial := by simp [readRegions]
    have ne : stateHeader initial ≠ stack initial := by
      intro eq; have h := congrArg Region.size eq; change 2096 = 192 at h; omega
    apply entry.stackSeparate (stateHeader initial) (List.mem_append_left _ member) ne _ hit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) (show off+i < 2096 by omega)
  unfold Discv5.IPFits.X86_64.policy
  rw [fits_stateBase entry run equalDone done bucketDone]
  change (⟨(fitsCallState initial result).mem.readSize .q (stateBase initial+BitVec.ofNat 64 2064),
    (fitsCallState initial result).mem.readSize .q (stateBase initial+BitVec.ofNat 64 2056),
    (fitsCallState initial result).mem.readSize .q (stateBase initial+BitVec.ofNat 64 2072),
    (fitsCallState initial result).mem.readSize .q (stateBase initial+BitVec.ofNat 64 2080),
    (fitsCallState initial result).mem.readSize .q (stateBase initial+BitVec.ofNat 64 2088) != 0⟩ : Discv5.IPFits.Policy) = _
  rw [word 2064 (by decide), word 2056 (by decide), word 2072 (by decide), word 2080 (by decide), word 2088 (by decide)]
  rfl

end Discv5.NodeAdd.X86_64
