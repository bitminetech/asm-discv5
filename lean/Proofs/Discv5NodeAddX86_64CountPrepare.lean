import Proofs.Discv5NodeAddX86_64FitsDecision
import Requirements.Discv5NodeCountX86_64

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem fits_return_registers {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs) :
    last.regs.r15 = scratchBase initial ∧ last.regs.r13 = result.regs.rax ∧
      last.regs.rbx = enrBase initial ∧ last.regs.rbp = recordBase initial := by
  have abi := X86_64.discv5_ip_fits.equal.abi (fitsAuthority g) _ _ _
    (fits_entry entry run equalDone done bucketDone accepted) fitsDone
  have nv := abi.2.2.2.1
  unfold Discv5.IPFits.X86_64.Nonvolatile at nv
  have regs := bucket_return_registers entry run equalDone done bucketDone
  simp [fitsCallState, fitsArg5, fitsArg4, fitsArg3, fitsArg2, fitsArg1, zeroRegister, movePC,
    Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView_q, regs] at nv
  exact ⟨nv.2.2.2.2.2, nv.2.2.2.1, nv.1, nv.2.1⟩

def admittedState (initial last : Cpu) := (fitsResultTest initial last).setRip (sitePC initial.rip ⟨54, by decide⟩)
def countArg1 (initial last : Cpu) := movePC (admittedState initial last) .rdi (admittedState initial last).regs.r15 (sitePC initial.rip ⟨55, by decide⟩)
def countArg2 (initial last : Cpu) := movePC (countArg1 initial last) .rsi (countArg1 initial last).regs.r13 (sitePC initial.rip ⟨56, by decide⟩)
def countArg3 (initial last : Cpu) := movePC (countArg2 initial last) .rdx (Value.trunc .d 1) (sitePC initial.rip ⟨57, by decide⟩)

theorem count_prepare {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    (admitted : last.regs.rax ≠ 0#64) :
    ∃ path, Replay initial.rip (continuation initial) last path (countArg3 initial last) ∧
      Cursor initial ⟨57, by decide⟩ (countArg3 initial last) ∧ path.length = 5 := by
  have ⟨test, _, _⟩ := fits_result_test entry run equalDone done bucketDone accepted fitsDone
  have branch := fits_decision entry run equalDone done bucketDone accepted fitsDone
  simp only [admitted, if_false] at branch
  have start := branch.2
  change Cursor initial ⟨54, by decide⟩ (admittedState initial last) at start
  obtain ⟨a, ac⟩ := start.moveAt (j := ⟨55, by decide⟩) entry .rdi .r15 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨55, by decide⟩ (countArg1 initial last) at ac
  obtain ⟨b, bc⟩ := ac.moveAt (j := ⟨56, by decide⟩) entry .rsi .r13 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨56, by decide⟩ (countArg2 initial last) at bc
  obtain ⟨c, cc⟩ := bc.immAt (j := ⟨57, by decide⟩) entry .rdx 1 5 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨57, by decide⟩ (countArg3 initial last) at cc
  exact ⟨_, (((test.append branch.1).append a).append b).append c, cc, by simp⟩

def countCallState (initial last : Cpu) : Cpu :=
  ((countArg3 initial last).push .q (sitePC initial.rip ⟨58, by decide⟩)).setRip (childPC initial.rip .count)

theorem count_target (base : Val) :
    sitePC base ⟨57, by decide⟩ + 5#64 + (-912 : Val) = childPC base .count := by
  simp [sitePC, offsets, childPC, childOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem native_count_call {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    (admitted : last.regs.rax ≠ 0#64) :
    Replay initial.rip (continuation initial) (countArg3 initial last)
      [observe (countArg3 initial last) (instructionAt ⟨57, by decide⟩)] (countCallState initial last) := by
  let i : Site := ⟨57, by decide⟩
  obtain ⟨_, _, start, _⟩ := count_prepare entry run equalDone done bucketDone accepted fitsDone admitted
  have codeMember : childCode initial .count ∈ codeRegions initial := by simp [codeRegions]
  have position : (childCode initial .count).Contains (childPC initial.rip .count) := by
    have pos := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ codeMember) (show 0 < childExtent .count by decide +kernel)
    simpa [childCode] using pos
  have targetCanonical : canonical (childPC initial.rip .count) = true :=
    (entry.codeGrant _ codeMember _ position).2
  have effect : step (instructionAt i) (countArg3 initial last) = countCallState initial last := by
    change step ⟨.call (.rel (-912)), 5⟩ (countArg3 initial last) = _
    have can : canonical ((countArg3 initial last).rip + 5#64 + (-912 : Val)) = true := by
      rw [start.pc, count_target]
      exact targetCanonical
    rw [Discv5.Bucket.X86_64.call_effect _ _ start.live can, start.pc, count_target]
    have next : sitePC initial.rip ⟨57, by decide⟩ + 5#64 = sitePC initial.rip ⟨58, by decide⟩ := by
      apply site_add
      decide +kernel
    rw [next]
    rfl
  exact start.instruction entry effect rfl

theorem count_call_registers {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs) :
    (countCallState initial last).regs.rdi = scratchBase initial ∧
    (countCallState initial last).regs.rsi = result.regs.rax ∧
    (countCallState initial last).regs.rdx = 1 ∧
    (countCallState initial last).regs.rsp = initial.regs.rsp - 96#64 ∧
    (countCallState initial last).rip = childPC initial.rip .count := by
  have sp := (fits_return_frame entry run equalDone done bucketDone accepted fitsDone).2.2.1
  have regs := fits_return_registers entry run equalDone done bucketDone accepted fitsDone
  simp [countCallState, countArg3, countArg2, countArg1, admittedState, fitsResultTest,
    testRegister, movePC, Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView_q,
    sp, regs.1, regs.2.1, BitVec.sub_sub, Value.trunc]
  decide +kernel

theorem count_call_return (initial last : Cpu) :
    Discv5.Requirements.NodeCount.X86_64.continuation (countCallState initial last) = sitePC initial.rip ⟨58, by decide⟩ := by
  unfold Discv5.Requirements.NodeCount.X86_64.continuation Discv5.Requirements.NodeCount.X86_64.stack countCallState
  change (((countArg3 initial last).mem.writeSize .q ((countArg3 initial last).regs.rsp - 8#64)
    (sitePC initial.rip ⟨58, by decide⟩)).readSize .q ((countArg3 initial last).regs.rsp - 8#64)) = _
  exact Discv5.Bucket.X86_64.read_write_word _ _ _

theorem count_mem_outside {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    {p : Address} (outside : ¬(stack initial).Contains p) :
    (countCallState initial last).mem.read p = initial.mem.read p := by
  change (((countArg3 initial last).mem.writeSize .q ((countArg3 initial last).regs.rsp - 8#64) _).read p) = _
  have sp : (countArg3 initial last).regs.rsp = initial.regs.rsp - 88#64 := by
    change last.regs.rsp = _
    exact (fits_return_frame entry run equalDone done bucketDone accepted fitsDone).2.2.1
  rw [sp, BitVec.sub_sub]
  change ((last.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [Discv5.Bucket.X86_64.writeN_outside]
  · exact (fits_return_frame entry run equalDone done bucketDone accepted fitsDone).2.2.2 p outside
  · intro j hj eq
    apply outside
    have h := Discv5.Bucket.X86_64.offset_in
      (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).1 hj
    exact (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).2 _ (by
      simpa [stackSlice] using eq ▸ h)

theorem count_context_value {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs) :
    (countCallState initial last).mem.readSize .q (scratchBase initial + 8#64) = stateBase initial := by
  unfold stateBase
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro i hi
  apply count_mem_outside entry run equalDone done bucketDone accepted fitsDone
  intro hit
  have member : scratch initial ∈ readRegions initial := by simp [readRegions]
  have ne : scratch initial ≠ stack initial := by
    intro eq; have h := congrArg Region.size eq; change 32 = 192 at h; omega
  apply entry.stackSeparate (scratch initial) (List.mem_append_left _ member) ne _ hit
  rw [BitVec.add_assoc, show 8#64 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  exact Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) (show 8+i < 32 by omega)

end Discv5.NodeAdd.X86_64
