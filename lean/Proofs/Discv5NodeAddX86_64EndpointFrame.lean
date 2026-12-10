import Proofs.Discv5NodeAddX86_64CopyFrame

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

theorem scratch_fits_disjoint {g : Grants} {s : Cpu} (entry : Entry g s enr)
    {p : Address} (hp : (stackSlice s 88 32).Contains p) : ¬(stackSlice s 192 96).Contains p := by
  have lower := entry.stackLower
  have a : (s.regs.rsp - 88#64).toNat = s.regs.rsp.toNat - 88 := by
    rw [BitVec.toNat_sub_of_le (by change 88 ≤ s.regs.rsp.toNat; omega)]; rfl
  have b : (s.regs.rsp - 192#64).toNat = s.regs.rsp.toNat - 192 := by
    rw [BitVec.toNat_sub_of_le (by change 192 ≤ s.regs.rsp.toNat; omega)]; rfl
  change (s.regs.rsp - 88#64).toNat ≤ p.toNat ∧ p.toNat < (s.regs.rsp - 88#64).toNat + 32 at hp
  change ¬((s.regs.rsp - 192#64).toNat ≤ p.toNat ∧ p.toNat < (s.regs.rsp - 192#64).toNat + 96)
  rw [a] at hp
  rw [b]
  omega

theorem fits_result_scratch {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    {p : Address} (hp : (stackSlice initial 88 32).Contains p) : last.mem.read p = child.mem.read p := by
  have safety := (X86_64.discv5_ip_fits.equal.memorySafety (fitsAuthority g) _ _ _
    (fits_entry entry run equalDone done bucketDone accepted) fitsDone).2
  rw [safety p (by
    rw [(fits_regions entry run equalDone done bucketDone).2.2.2.2.2.2.2.1]
    exact scratch_fits_disjoint entry hp)]
  exact fits_mem_scratch entry run equalDone done bucketDone hp

theorem first_count_scratch {g : Grants} {initial child final found result last counted : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    (mem : counted.mem = (countCallState initial last).mem)
    {p : Address} (hp : (stackSlice initial 88 32).Contains p) : counted.mem.read p = child.mem.read p := by
  rw [mem]
  change (((countArg3 initial last).mem.writeSize .q ((countArg3 initial last).regs.rsp - 8#64) _).read p) = _
  have sp : (countArg3 initial last).regs.rsp = initial.regs.rsp - 88#64 := by
    change last.regs.rsp = _
    exact (fits_return_frame entry run equalDone done bucketDone accepted fitsDone).2.2.1
  rw [sp, BitVec.sub_sub]
  change ((last.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [scratch_write entry hp]
  exact fits_result_scratch entry run equalDone done bucketDone accepted fitsDone hp

theorem second_count_scratch {g : Grants} {initial child final found result last counted second : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64)
    (mem : counted.mem = (countCallState initial last).mem)
    (secondMem : second.mem = (countSecondCallState initial counted).mem)
    {p : Address} (hp : (stackSlice initial 88 32).Contains p) : second.mem.read p = child.mem.read p := by
  rw [secondMem]
  change (((countSecondArg3 initial counted).mem.writeSize .q ((countSecondArg3 initial counted).regs.rsp - 8#64) _).read p) = _
  have sp' : (countSecondArg3 initial counted).regs.rsp = initial.regs.rsp - 88#64 := by
    change counted.regs.rsp = _; exact sp
  rw [sp', BitVec.sub_sub]
  change ((counted.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [scratch_write entry hp]
  exact first_count_scratch entry run equalDone done bucketDone accepted fitsDone mem hp


theorem copy3_input_scratch {g : Grants} {initial ready zero one two : Cpu}
    (entry : Entry g initial enr) (zeroFacts : ZeroReady initial ready)
    (facts1 : Copy1Ready initial ready zero) (facts2 : Copy2Ready initial ready one)
    (facts3 : Copy2Ready initial ready two)
    {zt : List Discv5.Zero.X86_64.Observation} {t1 t2 : List Discv5.Copy.X86_64.Observation}
    (z : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) zero zt)
    (c1 : Discv5.Copy.X86_64.Completed (copy1Call initial ready zero) one t1)
    (c2 : Discv5.Copy.X86_64.Completed (copy2Call initial one) two t2)
    {p : Address} (hp : (stackSlice initial 88 32).Contains p) :
    (copy3Call initial two).mem.read p = ready.mem.read p := by
  have stackPos := (stack_slice_nat entry (offset := 88) (width := 32) (by omega) (by omega)).2 p hp
  have tableAway : ¬(tableLoan initial).Contains p := by
    intro hit; exact entry.portableSeparate (tableLoan initial) (by simp) (stack initial)
      (List.mem_append_left _ (by simp)) _ hit stackPos
  have timerAway : ¬(refreshLoan initial).Contains p := by
    intro hit; exact entry.portableSeparate (refreshLoan initial) (by simp) (stack initial)
      (List.mem_append_left _ (by simp)) _ hit stackPos
  have pushAway := (scratch_disjoint entry hp).2
  change (((copy3Arg3 initial two).mem.writeSize .q ((copy3Arg3 initial two).regs.rsp - 8#64) _).read p) = _
  have sp : (copy3Arg3 initial two).regs.rsp = initial.regs.rsp - 88#64 := by
    change two.regs.rsp = _; exact facts3.stackPointer
  rw [sp, BitVec.sub_sub]
  change ((two.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [scratch_write entry hp,
    copy2_byte_frame entry zeroFacts facts2 c2 tableAway pushAway,
    copy1_byte_frame entry zeroFacts facts1 c1 tableAway pushAway,
    timer_before_frame entry zeroFacts tableAway timerAway,
    zero_byte_frame entry zeroFacts z tableAway pushAway]

theorem first_ready_scratch_byte {g : Grants} {initial child final found result last counted : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    (mem : counted.mem = (countCallState initial last).mem)
    {p : Address} (hp : (stackSlice initial 88 32).Contains p) :
    (firstReady initial counted).mem.read p = child.mem.read p := by
  change counted.mem.read p = _
  exact first_count_scratch entry run equalDone done bucketDone accepted fitsDone mem hp

theorem replacement_ready_scratch_byte {g : Grants} {initial child final found result last counted second : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64)
    (mem : counted.mem = (countCallState initial last).mem)
    (secondMem : second.mem = (countSecondCallState initial counted).mem)
    {p : Address} (hp : (stackSlice initial 88 32).Contains p) :
    (replacementReady initial second).mem.read p = child.mem.read p := by
  have preserved := second_count_scratch entry run equalDone done bucketDone accepted fitsDone sp mem secondMem hp
  by_cases small : second.regs.rax.toNat < 10 <;>
    simpa [replacementReady, replacementChoice, small, secondCountCompared, secondCountSaved,
      movePC, Cpu.setRip, Cpu.setReg] using preserved

theorem copy3_source_endpoint {g : Grants} {initial ready zero one two child : Cpu}
    (entry : Entry g initial enr) (zeroFacts : ZeroReady initial ready)
    (facts1 : Copy1Ready initial ready zero) (facts2 : Copy2Ready initial ready one)
    (facts3 : Copy2Ready initial ready two)
    {zt : List Discv5.Zero.X86_64.Observation} {t1 t2 : List Discv5.Copy.X86_64.Observation}
    (z : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) zero zt)
    (c1 : Discv5.Copy.X86_64.Completed (copy1Call initial ready zero) one t1)
    (c2 : Discv5.Copy.X86_64.Completed (copy2Call initial one) two t2)
    (endpoint : ∀ p, (stackSlice initial 88 32).Contains p → ready.mem.read p = child.mem.read p) :
    Discv5.Copy.X86_64.readBytes (copy3Call initial two).mem (initial.regs.rsp-88#64) 32 =
      Discv5.Copy.X86_64.readBytes child.mem (initial.regs.rsp-88#64) 32 := by
  apply copy_read_congr
  intro i hi
  have hp := Discv5.Bucket.X86_64.offset_in
    (stack_slice_nat entry (offset := 88) (width := 32) (by omega) (by omega)).1 hi
  change (stackSlice initial 88 32).Contains (initial.regs.rsp-88#64 + BitVec.ofNat 64 i) at hp
  rw [copy3_input_scratch entry zeroFacts facts1 facts2 facts3 z c1 c2 hp, endpoint _ hp]


theorem push_outside {g : Grants} {s : Cpu} (entry : Entry g s enr)
    {p : Address} (away : ¬(stackSlice s 96 8).Contains p) (m : Mem) (v : BitVec 64) :
    (m.writeN (s.regs.rsp - 96#64) v 8).read p = m.read p := by
  apply Discv5.Bucket.X86_64.writeN_outside
  intro j hj eq
  apply away
  have h := Discv5.Bucket.X86_64.offset_in
    (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).1 hj
  simpa [stackSlice] using eq ▸ h

theorem bucket_preserves_above {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    {p : Address} (away160 : ¬(stackSlice initial 160 64).Contains p)
    (away96 : ¬(stackSlice initial 96 8).Contains p) :
    result.mem.read p = child.mem.read p := by
  have bucketStable := (X86_64.discv5_bucket.equal.memorySafety (bucketAuthority g) _ _ _
    (bucket_entry entry run equalDone done) bucketDone).2
  have findStable := (X86_64.discv5_node_find.equal.memorySafety (findAuthority g) _ _ _
    (find_entry entry run equalDone) done).2
  have equalStable := ((X86_64.discv5_equal.equal.memorySafety (equalAuthority g) _
    (equal_entry entry run)).1 final sites equalDone.1).1
  rw [bucketStable p (by rw [(bucket_regions entry run equalDone done).2.2.2.2.1]; exact away160)]
  change ((found.mem.writeSize .q ((bucketArg2 initial found).regs.rsp - 8#64) _).read p) = _
  have sp : (bucketArg2 initial found).regs.rsp = initial.regs.rsp - 88#64 :=
    (find_result_frame entry run equalDone done).2.1
  rw [sp, BitVec.sub_sub]
  change ((found.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [push_outside entry away96]
  rw [findStable p (by rw [(find_regions entry run equalDone).2.2.2.2.2.1]; exact away160)]
  change ((final.mem.writeSize .q ((findArg2 initial final).regs.rsp - 8#64) _).read p) = _
  have sp' : (findArg2 initial final).regs.rsp = initial.regs.rsp - 88#64 := by
    change final.regs.rsp = _
    exact equal_return_stack entry run equalDone
  rw [sp', BitVec.sub_sub]
  change ((final.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [push_outside entry away96, equalStable]
  change ((child.mem.writeSize .q ((equalArg4 initial child).regs.rsp - 8#64) _).read p) = _
  rw [(equal_arguments entry run).2.2.2, BitVec.sub_sub]
  change ((child.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  exact push_outside entry away96 _ _

theorem fits_mem_above {g : Grants} {initial child final found result : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    {p : Address} (away160 : ¬(stackSlice initial 160 64).Contains p)
    (away96 : ¬(stackSlice initial 96 8).Contains p) :
    (fitsCallState initial result).mem.read p = child.mem.read p := by
  change (((fitsArg5 initial result).mem.writeSize .q ((fitsArg5 initial result).regs.rsp - 8#64) _).read p) = _
  have sp : (fitsArg5 initial result).regs.rsp = initial.regs.rsp - 88#64 := by
    change result.regs.rsp = _
    exact (bucket_result_frame entry run equalDone done bucketDone).2.2.1
  rw [sp, BitVec.sub_sub]
  change ((result.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [push_outside entry away96]
  exact bucket_preserves_above entry run equalDone done bucketDone away160 away96

theorem fits_result_above {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    {p : Address} (away192 : ¬(stackSlice initial 192 96).Contains p)
    (away160 : ¬(stackSlice initial 160 64).Contains p)
    (away96 : ¬(stackSlice initial 96 8).Contains p) : last.mem.read p = child.mem.read p := by
  have safety := (X86_64.discv5_ip_fits.equal.memorySafety (fitsAuthority g) _ _ _
    (fits_entry entry run equalDone done bucketDone accepted) fitsDone).2
  rw [safety p (by
    rw [(fits_regions entry run equalDone done bucketDone).2.2.2.2.2.2.2.1]
    exact away192)]
  exact fits_mem_above entry run equalDone done bucketDone away160 away96

theorem first_count_above {g : Grants} {initial child final found result last counted : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    (mem : counted.mem = (countCallState initial last).mem)
    {p : Address} (away192 : ¬(stackSlice initial 192 96).Contains p)
    (away160 : ¬(stackSlice initial 160 64).Contains p)
    (away96 : ¬(stackSlice initial 96 8).Contains p) : counted.mem.read p = child.mem.read p := by
  rw [mem]
  change (((countArg3 initial last).mem.writeSize .q ((countArg3 initial last).regs.rsp - 8#64) _).read p) = _
  have sp : (countArg3 initial last).regs.rsp = initial.regs.rsp - 88#64 := by
    change last.regs.rsp = _
    exact (fits_return_frame entry run equalDone done bucketDone accepted fitsDone).2.2.1
  rw [sp, BitVec.sub_sub]
  change ((last.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [push_outside entry away96]
  exact fits_result_above entry run equalDone done bucketDone accepted fitsDone away192 away160 away96

theorem second_count_above {g : Grants} {initial child final found result last counted second : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64)
    (mem : counted.mem = (countCallState initial last).mem)
    (secondMem : second.mem = (countSecondCallState initial counted).mem)
    {p : Address} (away192 : ¬(stackSlice initial 192 96).Contains p)
    (away160 : ¬(stackSlice initial 160 64).Contains p)
    (away96 : ¬(stackSlice initial 96 8).Contains p) : second.mem.read p = child.mem.read p := by
  rw [secondMem]
  change (((countSecondArg3 initial counted).mem.writeSize .q ((countSecondArg3 initial counted).regs.rsp - 8#64) _).read p) = _
  have sp' : (countSecondArg3 initial counted).regs.rsp = initial.regs.rsp - 88#64 := by
    change counted.regs.rsp = _; exact sp
  rw [sp', BitVec.sub_sub]
  change ((counted.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [push_outside entry away96]
  exact first_count_above entry run equalDone done bucketDone accepted fitsDone mem away192 away160 away96


def AboveFrame (s : Cpu) (p : Address) : Prop := (s.regs.rsp - 48#64).toNat ≤ p.toNat

theorem above_disjoint {g : Grants} {s : Cpu} (entry : Entry g s enr)
    {p : Address} (hp : AboveFrame s p) :
    ¬(stackSlice s 192 96).Contains p ∧ ¬(stackSlice s 160 64).Contains p ∧
      ¬(stackSlice s 96 8).Contains p := by
  have lower := entry.stackLower
  have a : (s.regs.rsp - 48#64).toNat = s.regs.rsp.toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (by change 48 ≤ s.regs.rsp.toNat; omega)]; rfl
  have b : (s.regs.rsp - 192#64).toNat = s.regs.rsp.toNat - 192 := by
    rw [BitVec.toNat_sub_of_le (by change 192 ≤ s.regs.rsp.toNat; omega)]; rfl
  have c : (s.regs.rsp - 160#64).toNat = s.regs.rsp.toNat - 160 := by
    rw [BitVec.toNat_sub_of_le (by change 160 ≤ s.regs.rsp.toNat; omega)]; rfl
  have d : (s.regs.rsp - 96#64).toNat = s.regs.rsp.toNat - 96 := by
    rw [BitVec.toNat_sub_of_le (by change 96 ≤ s.regs.rsp.toNat; omega)]; rfl
  change (s.regs.rsp - 48#64).toNat ≤ p.toNat at hp
  change ¬((s.regs.rsp - 192#64).toNat ≤ p.toNat ∧ p.toNat < (s.regs.rsp - 192#64).toNat + 96) ∧
    ¬((s.regs.rsp - 160#64).toNat ≤ p.toNat ∧ p.toNat < (s.regs.rsp - 160#64).toNat + 64) ∧
    ¬((s.regs.rsp - 96#64).toNat ≤ p.toNat ∧ p.toNat < (s.regs.rsp - 96#64).toNat + 8)
  rw [a] at hp
  rw [b,c,d]
  omega

theorem spill_above {g : Grants} {s : Cpu} (entry : Entry g s enr)
    {i j : Nat} (hi : i < 6) (hj : j < 8) :
    AboveFrame s (spillAddress s (i+1) + BitVec.ofNat 64 j) := by
  have low := entry.stackLower
  have high := s.regs.rsp.isLt
  have pos := slot_nat entry (n := i+1) (by omega)
  have base : (s.regs.rsp - 48#64).toNat = s.regs.rsp.toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (by change 48 ≤ s.regs.rsp.toNat; omega)]; rfl
  unfold AboveFrame
  rw [base, BitVec.toNat_add, pos, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j < 2^64 by omega),
    Nat.mod_eq_of_lt (show s.regs.rsp.toNat - 8*(i+1)+j < 2^64 by omega)]
  omega

theorem return_above {g : Grants} {s : Cpu} (entry : Entry g s enr) {j : Nat} (hj : j < 8) :
    AboveFrame s (s.regs.rsp + BitVec.ofNat 64 j) := by
  have low := entry.stackLower
  have member : returnSlot s ∈ readRegions s := by simp [readRegions]
  have valid := entry.readValid _ member
  have base : (s.regs.rsp - 48#64).toNat = s.regs.rsp.toNat - 48 := by
    rw [BitVec.toNat_sub_of_le (by change 48 ≤ s.regs.rsp.toNat; omega)]; rfl
  change s.regs.rsp.toNat + 8 ≤ 2^64 at valid
  unfold AboveFrame
  rw [base, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j < 2^64 by omega),
    Nat.mod_eq_of_lt (show s.regs.rsp.toNat+j < 2^64 by omega)]
  omega

theorem install_saved {g : Grants} {initial ready zero one two three four child : Cpu}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (zeroFacts : ZeroReady initial ready)
    (facts1 : Copy1Ready initial ready zero) (facts2 : Copy2Ready initial ready one)
    (facts3 : Copy2Ready initial ready two) (facts4 : Copy2Ready initial ready three)
    (record : three.regs.rbp = recordBase initial)
    {zt : List Discv5.Zero.X86_64.Observation} {t1 t2 t3 t4 : List Discv5.Copy.X86_64.Observation}
    (z : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) zero zt)
    (c1 : Discv5.Copy.X86_64.Completed (copy1Call initial ready zero) one t1)
    (c2 : Discv5.Copy.X86_64.Completed (copy2Call initial one) two t2)
    (c3 : Discv5.Copy.X86_64.Completed (copy3Call initial two) three t3)
    (c4 : Discv5.Copy.X86_64.Completed (copy4Call initial ready three) four t4)
    (prior : ∀ p, AboveFrame initial p → ready.mem.read p = child.mem.read p) :
    (∀ i < 6, four.mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i)) ∧
      four.mem.readSize .q initial.regs.rsp = continuation initial := by
  constructor
  · intro i hi
    rw [← returned_saved_word entry run hi]
    apply Discv5.Bucket.X86_64.read_word_unchanged
    intro j hj
    have pos := slot_inside entry (n := i+1) (by omega) (by omega) hj
    have above := spill_above entry hi hj
    have disjoint := above_disjoint entry above
    have tableAway : ¬(tableLoan initial).Contains (spillAddress initial (i+1) + BitVec.ofNat 64 j) := by
      intro hit; exact entry.portableSeparate (tableLoan initial) (by simp) (stack initial)
        (List.mem_append_left _ (by simp)) _ hit pos
    have timerAway : ¬(refreshLoan initial).Contains (spillAddress initial (i+1) + BitVec.ofNat 64 j) := by
      intro hit; exact entry.portableSeparate (refreshLoan initial) (by simp) (stack initial)
        (List.mem_append_left _ (by simp)) _ hit pos
    rw [install_byte_frame entry zeroFacts facts1 facts2 facts3 facts4 record z c1 c2 c3 c4 tableAway timerAway disjoint.2.2,
      prior _ above]
  · rw [← returned_return_slot entry run]
    apply Discv5.Bucket.X86_64.read_word_unchanged
    intro j hj
    have member : returnSlot initial ∈ readRegions initial := by simp [readRegions]
    have pos := Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) hj
    have above := return_above entry hj
    have disjoint := above_disjoint entry above
    have tableAway : ¬(tableLoan initial).Contains (initial.regs.rsp + BitVec.ofNat 64 j) := by
      intro hit; exact entry.portableSeparate (tableLoan initial) (by simp) (returnSlot initial)
        (List.mem_append_left _ (by simp)) _ hit pos
    have timerAway : ¬(refreshLoan initial).Contains (initial.regs.rsp + BitVec.ofNat 64 j) := by
      intro hit; exact entry.portableSeparate (refreshLoan initial) (by simp) (returnSlot initial)
        (List.mem_append_left _ (by simp)) _ hit pos
    rw [install_byte_frame entry zeroFacts facts1 facts2 facts3 facts4 record z c1 c2 c3 c4 tableAway timerAway disjoint.2.2,
      prior _ above]

theorem first_ready_above {g : Grants} {initial child final found result last counted : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    (mem : counted.mem = (countCallState initial last).mem)
    {p : Address} (hp : AboveFrame initial p) :
    (firstReady initial counted).mem.read p = child.mem.read p := by
  change counted.mem.read p = _
  have d := above_disjoint entry hp
  exact first_count_above entry run equalDone done bucketDone accepted fitsDone mem d.1 d.2.1 d.2.2

theorem replacement_ready_above {g : Grants} {initial child final found result last counted second : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64)
    (mem : counted.mem = (countCallState initial last).mem)
    (secondMem : second.mem = (countSecondCallState initial counted).mem)
    {p : Address} (hp : AboveFrame initial p) :
    (replacementReady initial second).mem.read p = child.mem.read p := by
  have d := above_disjoint entry hp
  have preserved := second_count_above entry run equalDone done bucketDone accepted fitsDone sp mem secondMem d.1 d.2.1 d.2.2
  by_cases small : second.regs.rax.toNat < 10 <;>
    simpa [replacementReady, replacementChoice, small, secondCountCompared, secondCountSaved,
      movePC, Cpu.setRip, Cpu.setReg] using preserved

end Discv5.NodeAdd.X86_64
