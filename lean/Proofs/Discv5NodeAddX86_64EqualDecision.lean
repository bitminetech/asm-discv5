import Proofs.Discv5NodeAddX86_64EqualLift

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline

def zeroRegister (s : Cpu) (r : GPR) (pc : Address) : Cpu :=
  {s with
    regs := s.regs.set r 0
    flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}
    rip := pc}

theorem Cursor.zeroAt {g : Grants} {initial s : Cpu} {i j : Site} (entry : Entry g initial enr)
    (start : Cursor initial i s) (r : GPR) (len : Nat)
    (op : instructionAt i = ⟨.bin .xor .d (.reg r) (.reg r), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := zeroRegister s r (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  have effect : step (instructionAt i) s = zeroRegister s r (sitePC initial.rip j) := by
    rw [op, step_xor_reg_reg .d r r start.live, start.pc, site_add _ i j _ next]
    simp [zeroRegister, Value.trunc, Value.writeView, Cpu.getReg]
  have obs : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect obs, ⟨rfl, start.live, start.image⟩⟩

def testRegister (s : Cpu) (r : GPR) (pc : Address) : Cpu :=
  {s with
    flags := Flags.logic .q (s.regs.get r) (s.oracle.bits s.oracle.cursor) s.flags
    oracle := {s.oracle with cursor := s.oracle.cursor + 1}
    rip := pc}

theorem Cursor.testRegisterAt {g : Grants} {initial s : Cpu} {i j : Site} (entry : Entry g initial enr)
    (start : Cursor initial i s) (reg : GPR) (op : instructionAt i = ⟨.bin .test .q (.reg reg) (.reg reg), 3⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + 3#64 = BitVec.ofNat 64 offsets[j.val]!) :
    let t := testRegister s reg (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧
    Cursor initial j t ∧ t.flags.zf = ((s.regs.get reg) == 0#64) := by
  have effect : step (instructionAt i) s = testRegister s reg (sitePC initial.rip j) := by
    rw [op, step_test_reg_reg .q reg reg start.live, start.pc, site_add _ i j 3#64 next]
    simp [testRegister, Cpu.getReg, Regs.get]
  have obs : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect obs, ⟨rfl, start.live, start.image⟩,
    by simp [testRegister, Flags.logic, Flags.fromResult, Value.isZero]⟩

def resultMove (initial final : Cpu) := movePC final .rcx final.regs.rax (sitePC initial.rip ⟨21, by decide⟩)
def resultZero (initial final : Cpu) := zeroRegister (resultMove initial final) .rax (sitePC initial.rip ⟨22, by decide⟩)
def resultTest (initial final : Cpu) := testRegister (resultZero initial final) .rcx (sitePC initial.rip ⟨23, by decide⟩)

theorem equal_result_test {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites) :
    ∃ events, Replay initial.rip (continuation initial) final events (resultTest initial final) ∧
      Cursor initial ⟨23, by decide⟩ (resultTest initial final) ∧
      (resultTest initial final).flags.zf = (final.regs.rax == 0#64) ∧
      (resultTest initial final).regs.rax = 0#64 ∧ events.length = 3 := by
  have ⟨a, ac⟩ := (equal_return_cursor entry run complete).moveAt (j := ⟨21, by decide⟩) entry .rcx .rax 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨21, by decide⟩ (resultMove initial final) at ac
  have ⟨b, bc⟩ := ac.zeroAt (j := ⟨22, by decide⟩) entry .rax 2 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨22, by decide⟩ (resultZero initial final) at bc
  have ⟨c, cc, flag⟩ := bc.testRegisterAt (j := ⟨23, by decide⟩) entry .rcx (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨23, by decide⟩ (resultTest initial final) at cc
  refine ⟨_, (a.append b).append c, cc, ?_, ?_, by simp⟩
  · simpa [resultTest, resultZero, resultMove, testRegister, zeroRegister, movePC, Regs.get, Regs.set] using flag
  · simp [resultTest, resultZero, resultMove, testRegister, zeroRegister, movePC, Regs.get, Regs.set]

theorem equal_decision {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites) :
    if final.regs.rax = 0#64 then
      Replay initial.rip (continuation initial) (resultTest initial final) [event initial.rip ⟨23, by decide⟩]
        ((resultTest initial final).setRip (sitePC initial.rip ⟨24, by decide⟩)) ∧
      Cursor initial ⟨24, by decide⟩ ((resultTest initial final).setRip (sitePC initial.rip ⟨24, by decide⟩))
    else
      Replay initial.rip (continuation initial) (resultTest initial final) [event initial.rip ⟨23, by decide⟩]
        ((resultTest initial final).setRip (sitePC initial.rip ⟨109, by decide⟩)) ∧
      Cursor initial ⟨109, by decide⟩ ((resultTest initial final).setRip (sitePC initial.rip ⟨109, by decide⟩)) := by
  obtain ⟨_, _, cursor, flag, _, _⟩ := equal_result_test entry run complete
  by_cases zero : final.regs.rax = 0#64
  · simp only [zero, if_pos]
    apply cursor.branchAt entry .ne 356 false 6 (by decide +kernel)
    · change (!(resultTest initial final).flags.zf) = false
      rw [flag]
      simp [zero]
    · decide +kernel
  · simp only [zero]
    apply cursor.branchAt entry .ne 356 true 6 (by decide +kernel)
    · change (!(resultTest initial final).flags.zf) = true
      rw [flag]
      simp [zero]
    · decide +kernel

theorem equal_saved_word {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    {i : Nat} (used : i < 6) :
    final.mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i) := by
  have ce := equal_entry entry run
  have memory := ((X86_64.discv5_equal.equal.memorySafety (equalAuthority g) _ ce).1 final sites complete.1).1
  rw [memory, ← returned_saved_word entry run used]
  change ((child.mem.writeSize .q ((equalArg4 initial child).regs.rsp - 8#64) _).readSize .q _) = _
  rw [(equal_arguments entry run).2.2.2, BitVec.sub_sub]
  change ((child.mem.writeSize .q (spillAddress initial 12) _).readSize .q _) = _
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro j hj
  exact Discv5.Bucket.X86_64.writeN_outside child.mem _ _ _ 8
    (slots_separate entry (i := i+1) (k := 12) (by omega) (by omega) (by omega) (by omega) (by omega) j hj)

theorem equal_caller_return {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites) :
    final.mem.readSize .q initial.regs.rsp = continuation initial := by
  have ce := equal_entry entry run
  have memory := ((X86_64.discv5_equal.equal.memorySafety (equalAuthority g) _ ce).1 final sites complete.1).1
  rw [memory]
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro j hj
  exact equal_mem_outside entry run (by
    intro hit
    have member : returnSlot initial ∈ readRegions initial := by simp [readRegions]
    have ne : returnSlot initial ≠ stack initial := by
      intro eq
      have h := congrArg Region.size eq
      change 8 = 192 at h
      omega
    exact entry.stackSeparate (returnSlot initial) (List.mem_append_left _ member) ne _ hit
      (Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) hj))

theorem equal_return_stack {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites) :
    final.regs.rsp = initial.regs.rsp - 88#64 := by
  have ce := equal_entry entry run
  have abi := X86_64.discv5_equal.equal.abi (equalAuthority g) _ _ _ ce complete
  rw [abi.2.1]
  change (equalCallState initial child).regs.rsp + 8#64 = _
  rw [(equal_call_registers entry run).2.2.2.1]
  have eq : 96#64 = 88#64 + 8#64 := by decide
  rw [eq, ← BitVec.sub_sub, BitVec.sub_add_cancel]

def selfRejectedState (initial final : Cpu) :=
  (resultTest initial final).setRip (sitePC initial.rip ⟨109, by decide⟩)
def selfReleasedState (initial final : Cpu) :=
  releaseFrame (selfRejectedState initial final) (sitePC initial.rip ⟨110, by decide⟩)

theorem self_rejection_finish {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (self : final.regs.rax ≠ 0#64) :
    ∃ events, Replay initial.rip (continuation initial) final events (finishState initial (selfReleasedState initial final)) ∧
      (finishState initial (selfReleasedState initial final)).regs.rax = 0#64 ∧
      (finishState initial (selfReleasedState initial final)).regs.rsp = initial.regs.rsp + 8#64 ∧
      (finishState initial (selfReleasedState initial final)).regs.rbx = initial.regs.rbx ∧
      (finishState initial (selfReleasedState initial final)).regs.rbp = initial.regs.rbp ∧
      (finishState initial (selfReleasedState initial final)).regs.r12 = initial.regs.r12 ∧
      (finishState initial (selfReleasedState initial final)).regs.r13 = initial.regs.r13 ∧
      (finishState initial (selfReleasedState initial final)).regs.r14 = initial.regs.r14 ∧
      (finishState initial (selfReleasedState initial final)).regs.r15 = initial.regs.r15 ∧ events.length = 12 := by
  obtain ⟨events, tested, _, _, zeroRax, testLength⟩ := equal_result_test entry run complete
  have branch := equal_decision entry run complete
  simp only [self] at branch
  have released := release_frame entry branch.2
  have sp : (selfReleasedState initial final).regs.rsp = spillAddress initial 6 := by
    change final.regs.rsp + 40#64 = _
    rw [equal_return_stack entry run complete]
    change (initial.regs.rsp - 88#64) + 40#64 = initial.regs.rsp - 48#64
    have eq : 88#64 = 48#64 + 40#64 := by decide
    rw [eq, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have zero : afterPop initial (selfReleasedState initial final) 0 = selfReleasedState initial final := by
    change {selfReleasedState initial final with regs := {(selfReleasedState initial final).regs with rsp := spillAddress initial 6}} = _
    rw [← sp]
  have live : (selfReleasedState initial final).ms = none := released.2.live
  have image : ImageLoaded initial.rip (selfReleasedState initial final).mem := released.2.image
  have saved (i : Nat) (hi : i < 6) : (selfReleasedState initial final).mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i) := by
    change final.mem.readSize .q (spillAddress initial (i+1)) = _
    exact equal_saved_word entry run complete hi
  have link : (selfReleasedState initial final).mem.readSize .q initial.regs.rsp = continuation initial := by
    change final.mem.readSize .q initial.regs.rsp = continuation initial
    exact equal_caller_return entry run complete
  have finished := finish entry live image saved link
  rw [zero] at finished
  have regs := finish_registers initial (selfReleasedState initial final)
  refine ⟨_, ((tested.append branch.1).append released.1).append finished, ?_, regs.1, regs.2.1, regs.2.2.1, regs.2.2.2.1, regs.2.2.2.2.1, regs.2.2.2.2.2.1, regs.2.2.2.2.2.2.1, by simp [testLength, popTrace]⟩
  exact regs.2.2.2.2.2.2.2.trans zeroRax

theorem byte_equal_congr (l l' r r' : Nat → BitVec 8) (n : Nat)
    (left : ∀ i < n, l i = l' i) (right : ∀ i < n, r i = r' i) :
    Discv5.Reference.byteEqual l r n = Discv5.Reference.byteEqual l' r' n := by
  unfold Discv5.Reference.byteEqual
  have same : ((List.range n).all fun i => l i == r i) = ((List.range n).all fun i => l' i == r' i) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
    exact forall_congr' (fun i => imp_congr_right (fun h => by rw [left i h, right i h]))
  rw [same]

theorem equal_reference_original {g : Grants} {initial child : Cpu} (entry : Entry g initial enr)
    (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child) :
    Discv5.Requirements.ByteEqual.X86_64.referenceResult (equalCallState initial child) =
      Discv5.Reference.byteEqual
        (fun i => initial.mem.read (stateBase initial + 72#64 + BitVec.ofNat 64 i))
        (fun i => initial.mem.read (enrBase initial + BitVec.ofNat 64 i)) 32 := by
  unfold Discv5.Requirements.ByteEqual.X86_64.referenceResult
  rw [show Discv5.Requirements.ByteEqual.X86_64.left (equalCallState initial child) = stateBase initial + 72#64 from (equal_call_registers entry run).1]
  rw [show Discv5.Requirements.ByteEqual.X86_64.right (equalCallState initial child) = enrBase initial from (equal_call_registers entry run).2.1]
  rw [show Discv5.Requirements.ByteEqual.X86_64.count (equalCallState initial child) = 32 by
    unfold Discv5.Requirements.ByteEqual.X86_64.count
    rw [(equal_call_registers entry run).2.2.1]
    decide]
  have leftMember : stateHeader initial ∈ readRegions initial := by simp [readRegions]
  have rightMember : enrInput initial ∈ readRegions initial := by simp [readRegions]
  have leftNe : stateHeader initial ≠ stack initial := by
    intro eq
    have h := congrArg Region.size eq
    change 2096 = 192 at h
    omega
  have rightNe : enrInput initial ≠ stack initial := by
    intro eq
    have h := congrArg Region.size eq
    change 128 = 192 at h
    omega
  apply byte_equal_congr
  · intro i hi
    apply equal_mem_outside entry run
    intro hit
    apply entry.stackSeparate (stateHeader initial) (List.mem_append_left _ leftMember) leftNe _ hit
    rw [BitVec.add_assoc, show 72#64 = BitVec.ofNat 64 72 from rfl, ← BitVec.ofNat_add]
    exact Discv5.Bucket.X86_64.offset_in (entry.readValid _ leftMember) (show 72+i < 2096 by omega)
  · intro i hi
    apply equal_mem_outside entry run
    intro hit
    apply entry.stackSeparate (enrInput initial) (List.mem_append_left _ rightMember) rightNe _ hit
    exact Discv5.Bucket.X86_64.offset_in (entry.readValid _ rightMember) (show i < 128 by omega)

theorem self_rejected_execution {g : Grants} {initial : Cpu} (entry : Entry g initial enr)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (self : Discv5.Reference.byteEqual
        (fun i => initial.mem.read (stateBase initial + 72#64 + BitVec.ofNat 64 i))
        (fun i => initial.mem.read (enrBase initial + BitVec.ofNat 64 i)) 32 ≠ 0#64) :
    ∃ t events, Replay initial.rip (continuation initial) initial events t ∧
      t.rip = continuation initial ∧ t.regs.rax = 0#64 ∧ t.regs.rsp = initial.regs.rsp + 8#64 ∧
      t.regs.rbx = initial.regs.rbx ∧ t.regs.rbp = initial.regs.rbp ∧ t.regs.r12 = initial.regs.r12 ∧
      t.regs.r13 = initial.regs.r13 ∧ t.regs.r14 = initial.regs.r14 ∧ t.regs.r15 = initial.regs.r15 ∧
      (∀ p, ¬(stack initial).Contains p → t.mem.read p = initial.mem.read p) ∧ events.length ≤ 359 := by
  obtain ⟨child, run, childPath⟩ := endpoint_completed entry
  have status := congrArg Prod.fst run.2.2.2.2
  rw [endpoint_fields entry] at status
  change child.regs.rax = _ at status
  have accepted' : child.regs.rax ≠ 0#64 := by rw [status]; exact accepted
  obtain ⟨_, setupPath, _, setupLength⟩ := equal_prepare entry run accepted'
  have callPath := native_equal_call entry run accepted'
  obtain ⟨final, sites, _, complete, equalPath, equalLength, semantic, memory, _⟩ := equal_completed entry run
  have self' : final.regs.rax ≠ 0#64 := by
    rw [semantic, equal_reference_original entry run]
    exact self
  obtain ⟨_, tail, zero, rsp, rbx, rbp, r12, r13, r14, r15, tailLength⟩ := self_rejection_finish entry run complete self'
  have before := (((native_frame entry).append (native_setup entry).1).append (native_endpoint_call entry)).append childPath
  have full := (((before.append setupPath).append callPath).append equalPath).append tail
  refine ⟨_, _, full, rfl, zero, rsp, rbx, rbp, r12, r13, r14, r15, ?_, ?_⟩
  · intro p outside
    change final.mem.read p = initial.mem.read p
    rw [memory]
    exact equal_mem_outside entry run outside
  · have bound := Discv5.ENREndpoint.X86_64.expected_bound (Discv5.ENREndpoint.X86_64.fields (endpointCallState initial).mem (Discv5.ENREndpoint.X86_64.source (endpointCallState initial)))
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      Discv5.ENREndpoint.X86_64.fullTrace, prologueTrace, setupLength, equalLength, tailLength]
    omega

end Discv5.NodeAdd.X86_64
