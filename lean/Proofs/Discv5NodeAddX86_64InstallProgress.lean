import Proofs.Discv5NodeAddX86_64RefreshCopy
import Proofs.Discv5NodeAddX86_64SlotBytes

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

theorem native_install_completed {g : Grants} {initial child ready : Cpu}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (facts : ZeroReady initial ready) (cursor : Cursor initial ⟨72, by decide⟩ ready)
    (base : ready.regs.r15 = scratchBase initial) (source : ready.regs.rbx = enrBase initial)
    (record : ready.regs.rbp = recordBase initial)
    (prior : ∀ p, AboveFrame initial p → ready.mem.read p = child.mem.read p) :
    ∃ finished trace, Replay initial.rip (continuation initial) ready trace finished ∧
      finished.regs.rax = ready.regs.r12 ∧ finished.regs.rsp = initial.regs.rsp + 8#64 ∧ finished.rip = continuation initial ∧ Nonvolatile initial finished ∧
      (∀ p, ¬(stack initial).Contains p → ¬(tableLoan initial).Contains p →
        ¬(refreshLoan initial).Contains p → finished.mem.read p = ready.mem.read p) ∧
      (∀ p, ¬(stack initial).Contains p → ¬(⟨ready.regs.r12,448⟩ : Region).Contains p →
        ¬(refreshLoan initial).Contains p → finished.mem.read p = ready.mem.read p) ∧
      finished.mem.readSize .q (stateBase initial+168#64) =
        (if initial.mem.readSize .q (stateBase initial+168#64) = 0#64 then
          initial.mem.readSize .q (scratchBase initial+24#64) + 1000#64
        else initial.mem.readSize .q (stateBase initial+168#64)) ∧
      Discv5.Copy.X86_64.readBytes finished.mem (ready.regs.r12 + 144#64) (recordLength initial) =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes initial.mem (payloadBase initial) (recordLength initial)) ∧ trace.length ≤ 911 ∧
      ((∀ p, (stackSlice initial 88 32).Contains p → ready.mem.read p = child.mem.read p) →
        ∀ i < 448, finished.mem.read (ready.regs.r12 + BitVec.ofNat 64 i) =
          installedByte initial enr
            (endpointByte (Discv5.ENREndpoint.reference
              (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).2)
            (ready.regs.r14.setWidth 8) (ready.regs.r13.setWidth 8) i) := by
  obtain ⟨i, fit, slot⟩ := facts.slot
  have nonzero : ready.regs.r12 ≠ 0#64 := slot ▸ find_slot_nonzero entry fit
  obtain ⟨before, prep, atCall, _, _, prepLength⟩ := cursor.zeroPrepare entry nonzero
  have call := atCall.nativeZeroCall entry
  obtain ⟨zero, zeroTrace, zeroDone, zeroLength, _, alive, stack, slot12, reg13, reg14, reg15, regbx, regrbp, df, _⟩ := zero_completed entry facts
  have zeroBase := (zero_call_registers facts).2.2.2.1
  have zeroPath := zeroDone.1
  rw [zeroBase] at zeroPath
  obtain ⟨zeroEvents, nativeZero, zeroLift⟩ := inline_zero entry zeroPath
  have zeroSource : zero.regs.rbx = enrBase initial := regbx.trans source
  have zeroRecord : zero.regs.rbp = recordBase initial := regrbp.trans record
  have zeroScratch : zero.regs.r15 = scratchBase initial := reg15.trans base
  have facts1 := copy1_ready entry facts zeroDone slot12 zeroSource stack df alive
  obtain ⟨setup1, prep1, cursor1, prepLength1⟩ := copy1_prepare entry facts zeroDone alive slot12 zeroScratch
  have call1 := native_copy1_call entry cursor1
  obtain ⟨one, trace1, steps1, done1, run1, copyLength1, _, live1, _, _⟩ := copy1_completed entry facts facts1
  have next1 := copy1_return_cursor entry facts facts1 done1 live1
  have facts2 := copy2_ready entry facts facts1 done1 live1
  have record1 := copy1_record entry facts facts1 done1 zeroRecord
  obtain ⟨setup2, prep2, cursor2, prepLength2⟩ := copy2_prepare entry next1
  have call2 := native_copy2_call entry cursor2
  obtain ⟨two, trace2, steps2, done2, run2, copyLength2, _, live2, _, _⟩ := copy2_completed entry facts facts2
  have next2 := copy2_return_cursor entry facts facts2 done2 live2
  have facts3 := copy3_ready entry facts facts2 done2 live2
  have record2 := copy2_record entry facts facts2 done2 record1
  obtain ⟨setup3, prep3, cursor3, prepLength3⟩ := copy3_prepare entry next2
  have call3 := native_copy3_call entry cursor3
  obtain ⟨three, trace3, steps3, done3, run3, copyLength3, _, live3, _, _⟩ := copy3_completed entry facts facts3
  have next3 := copy3_return_cursor entry facts facts3 done3 live3
  have facts4 := copy4_ready entry facts facts3 done3 live3
  have record3 := copy3_record entry facts facts3 done3 record2
  obtain ⟨fields, writeFields, cursor4, fieldLength⟩ := install_fields entry facts next3 facts4.slot
  obtain ⟨setup4, prep4, cursor5, prepLength4⟩ := copy4_prepare entry cursor4
  have call4 := native_copy4_call entry cursor5
  obtain ⟨four, trace4, steps4, done4, run4, copyLength4, _, live4, _, copiedPayload⟩ := copy4_completed entry facts facts4 record3
  have next4 := copy4_return_cursor entry facts facts4 record3 done4 live4
  have saved := install_saved entry run facts facts1 facts2 facts3 facts4 record3 zeroDone done1 done2 done3 done4 prior
  have slot4 := copy4_slot entry facts facts4 record3 done4
  have sp := (copy4_registers entry facts facts4 record3).2.2.2.1
  have abi := X86_64.discv5_copy.equal.abi (copyAuthority g) _ _ _ (copy4_entry entry facts facts4 record3) done4
  have fourthStack : four.regs.rsp = initial.regs.rsp - 88#64 := by rw [abi.2.1, sp]; bv_decide
  obtain ⟨tail, exit, value, resultStack, tailLength⟩ := install_finish entry next4 fourthStack slot4 saved.1 saved.2
  have whole := (((((((((((((prep.append call).append nativeZero).append prep1).append call1).append run1).append prep2).append call2).append run2).append prep3).append call3).append run3).append writeFields).append prep4).append call4
  have all := ((whole.append run4).append exit)
  refine ⟨_, _, all, value, resultStack, rfl, finish_nonvolatile _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p awayStack awayTable awayTimer
    have awayPush : ¬(stackSlice initial 96 8).Contains p := by
      intro hit
      exact awayStack ((stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).2 p hit)
    change four.mem.read p = ready.mem.read p
    rw [copy4_byte_frame entry facts facts4 record3 done4 awayTable awayPush,
      copy3_byte_frame entry facts facts3 done3 awayTable awayPush,
      copy2_byte_frame entry facts facts2 done2 awayTable awayPush,
      copy1_byte_frame entry facts facts1 done1 awayTable awayPush,
      timer_before_frame entry facts awayTable awayTimer,
      zero_byte_frame entry facts zeroDone awayTable awayPush]
  · intro p awayStack awaySlot awayTimer
    have awayPush : ¬(stackSlice initial 96 8).Contains p := by
      intro hit
      exact awayStack ((stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).2 p hit)
    change four.mem.read p = ready.mem.read p
    rw [copy4_slot_frame entry facts facts4 record3 done4 awaySlot awayPush,
      copy3_slot_frame entry facts facts3 done3 awaySlot awayPush,
      copy2_slot_frame entry facts facts2 done2 awaySlot awayPush,
      copy1_slot_frame entry facts facts1 done1 awaySlot awayPush,
      timer_before_slot_frame entry facts awaySlot awayTimer,
      zero_slot_frame entry facts zeroDone awaySlot awayPush]
  · change four.mem.readSize .q (stateBase initial+168#64) = _
    rw [← timer_ready_value entry facts zeroDone zeroScratch]
    apply Discv5.Bucket.X86_64.read_word_unchanged
    intro j hj
    have timer : (refreshLoan initial).Contains (stateBase initial+168#64+BitVec.ofNat 64 j) := by
      have member : refreshLoan initial ∈ writeRegions initial := by simp [writeRegions]
      exact Discv5.Bucket.X86_64.offset_in (entry.writeValid _ member) hj
    have table : ¬(tableLoan initial).Contains (stateBase initial+168#64+BitVec.ofNat 64 j) :=
      fun hit => refresh_table_apart entry _ timer hit
    have push : ¬(stackSlice initial 96 8).Contains (stateBase initial+168#64+BitVec.ofNat 64 j) := by
      intro hit
      have stackHit := (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).2 _ hit
      exact entry.portableSeparate (refreshLoan initial) (by simp) (Discv5.NodeAdd.X86_64.stack initial)
        (List.mem_append_left _ (by simp)) _ timer stackHit
    rw [copy4_byte_frame entry facts facts4 record3 done4 table push,
      copy3_byte_frame entry facts facts3 done3 table push,
      copy2_byte_frame entry facts facts2 done2 table push,
      copy1_byte_frame entry facts facts1 done1 table push]
  · change Discv5.Copy.X86_64.readBytes four.mem (ready.regs.r12+144#64) (recordLength initial) = _
    rw [copiedPayload, copy4_source_original entry facts facts4]
  · simp only [List.length_append, List.length_cons, List.length_nil, whole,
      prepLength, zeroLift, zeroLength, copyLength1, prepLength2, copyLength2,
      prepLength3, copyLength3, fieldLength, prepLength4, copyLength4, tailLength]
    have record := entry.recordBound
    omega
  · intro endpoint i within
    change four.mem.read (ready.regs.r12 + BitVec.ofNat 64 i) = _
    rw [installed_slot_byte entry facts facts1 facts2 facts3 facts4 record3 zeroScratch
      zeroDone done1 done2 done3 done4 within, reg13, reg14]
    unfold installedByte
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rename_i hit
            have eq := copy3_source_endpoint entry facts facts1 facts2 facts3 zeroDone done1 done2 endpoint
            dsimp only
            rw [copy_bytes_equality eq (show i-72 < 32 by omega),
              read_endpoint_byte _ _ (show i-72 < 32 by omega)]
            have value := congrArg Prod.snd run.2.2.2.2
            rw [endpoint_fields entry] at value
            change readEndpoint child.mem (Discv5.ENREndpoint.X86_64.destination (endpointCallState initial)) = _ at value
            rw [Discv5.ENREndpoint.X86_64.destination, (endpoint_call_registers initial).2.1] at value
            rw [value]
          · rfl


theorem native_null_slot_completed {g : Grants} {initial child ready : Cpu}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (cursor : Cursor initial ⟨72, by decide⟩ ready) (empty : ready.regs.r12 = 0#64)
    (sp : ready.regs.rsp = initial.regs.rsp - 88#64)
    (prior : ∀ p, AboveFrame initial p → ready.mem.read p = child.mem.read p) :
    ∃ finished trace, Replay initial.rip (continuation initial) ready trace finished ∧
      finished.regs.rax = 0#64 ∧ finished.regs.rsp = initial.regs.rsp + 8#64 ∧ finished.rip = continuation initial ∧ Nonvolatile initial finished ∧ finished.mem = ready.mem ∧ trace.length = 11 := by
  have branch := cursor.slotDecision entry
  simp only [empty, if_pos] at branch
  obtain ⟨before, path, endCursor, pathLength⟩ := branch
  let s := (slotTested initial ready).setRip (sitePC initial.rip ⟨109, by decide⟩)
  have saved := saved_from_above entry run (s := s) prior
  have stack : s.regs.rsp = initial.regs.rsp - 88#64 := sp
  obtain ⟨tail, finished, execution, value, resultStack, rip, kept, memory, tailLength⟩ := retain_finish entry endCursor stack saved.1 saved.2
  have result : s.regs.rax = 0#64 := by
    simp [s, slotTested, slotZeroed, testRegister, zeroRegister, Cpu.setRip, Regs.get, Regs.set,
      Value.trunc, Size.mask]
  exact ⟨finished, _, path.append execution, value.trans result, resultStack, rip, kept, memory, by simp [pathLength, tailLength]⟩

theorem native_first_selection {g : Grants} {initial child final found result last counted : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    {fs : List Discv5.IPFits.X86_64.Access} {ct : List Discv5.Model.NodeCount.X86_64.Observation}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct)
    (pc : counted.rip = sitePC initial.rip ⟨58, by decide⟩) (alive : counted.ms = none)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64) (mem : counted.mem = (countCallState initial last).mem)
    (value : Discv5.Requirements.NodeCount.X86_64.returnValues counted = expectedCount initial result.regs.rax 1)
    (small : counted.regs.rax.toNat < 16) :
    ∃ finished path, Replay initial.rip (continuation initial) counted path finished ∧
      finished.regs.rax = counted.regs.rdx ∧ finished.regs.rsp = initial.regs.rsp + 8#64 ∧ finished.rip = continuation initial ∧ Nonvolatile initial finished ∧
      (∀ p, ¬(stack initial).Contains p → ¬(tableLoan initial).Contains p →
        ¬(refreshLoan initial).Contains p → finished.mem.read p = initial.mem.read p) ∧
      (∀ p, ¬(stack initial).Contains p → ¬(⟨finished.regs.rax,448⟩ : Region).Contains p →
        ¬(refreshLoan initial).Contains p → finished.mem.read p = initial.mem.read p) ∧ path.length ≤ 916 ∧ Rollback initial finished := by
  have start := count_return_cursor entry run equalDone done bucketDone accepted fitsDone counted pc alive mem
  obtain ⟨before, path, cursor, slot, _, selectLength⟩ := start.firstReady entry small
  have prior : ∀ p, AboveFrame initial p → (firstReady initial counted).mem.read p = child.mem.read p := by
    intro p hp
    exact first_ready_above entry run equalDone done bucketDone accepted fitsDone mem hp
  by_cases empty : counted.regs.rdx = 0#64
  · have isEmpty : (firstReady initial counted).regs.r12 = 0#64 := slot.trans empty
    have stack : (firstReady initial counted).regs.rsp = initial.regs.rsp - 88#64 := by
      simpa [firstReady, firstTyped, availableFirst, countCompared, countSaved, movePC,
        Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView_q] using sp
    obtain ⟨finished, tail, execution, result, resultStack, rip, kept, unchanged, nullLength⟩ := native_null_slot_completed entry run cursor isEmpty stack prior
    refine ⟨finished, _, path.append execution, result.trans empty.symm, resultStack, rip, kept, ?_, ?_, ?_, ?_⟩
    · intro p away _ _
      rw [unchanged]
      change counted.mem.read p = _
      rw [mem]
      exact count_mem_outside entry run equalDone done bucketDone accepted fitsDone away
    · intro p away _ _
      rw [unchanged]
      change counted.mem.read p = _
      rw [mem]
      exact count_mem_outside entry run equalDone done bucketDone accepted fitsDone away
    · simp [selectLength, nullLength]
    · intro _ p away
      rw [unchanged]
      change counted.mem.read p = _
      rw [mem]
      exact count_mem_outside entry run equalDone done bucketDone accepted fitsDone away
  · have facts := first_zero_ready entry run equalDone done bucketDone accepted fitsDone complete sp alive mem value empty
    have base := first_ready_scratch entry run equalDone done bucketDone accepted fitsDone complete
    have source := first_ready_enr entry run equalDone done bucketDone accepted fitsDone complete
    have record := first_ready_record entry run equalDone done bucketDone accepted fitsDone complete
    obtain ⟨finished, tail, execution, result, resultStack, rip, kept, frame, slotFrame, timerResult, payload, installBound, _⟩ := native_install_completed entry run facts cursor base source record prior
    refine ⟨finished, _, path.append execution, result.trans slot, resultStack, rip, kept, ?_, ?_, ?_, ?_⟩
    · intro p away table timer
      rw [frame p away table timer]
      change counted.mem.read p = _
      rw [mem]
      exact count_mem_outside entry run equalDone done bucketDone accepted fitsDone away
    · intro p away selected timer
      rw [result] at selected
      rw [slotFrame p away selected timer]
      change counted.mem.read p = _
      rw [mem]
      exact count_mem_outside entry run equalDone done bucketDone accepted fitsDone away
    · simp only [List.length_append, selectLength]; omega
    · intro rejected
      exact False.elim (empty ((result.trans slot).symm.trans rejected))

theorem native_replacement_selection {g : Grants} {initial child final found result last counted second : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    {fs : List Discv5.IPFits.X86_64.Access} {ct st : List Discv5.Model.NodeCount.X86_64.Observation}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64) (alive : counted.ms = none)
    (mem : counted.mem = (countCallState initial last).mem)
    (completeSecond : Discv5.Requirements.NodeCount.X86_64.Completed (countSecondCallState initial counted) second st)
    (pc : second.rip = sitePC initial.rip ⟨67, by decide⟩) (secondLive : second.ms = none)
    (secondSp : second.regs.rsp = initial.regs.rsp - 88#64) (secondMem : second.mem = (countSecondCallState initial counted).mem)
    (value : Discv5.Requirements.NodeCount.X86_64.returnValues second = expectedCount initial result.regs.rax 2) :
    ∃ finished path, Replay initial.rip (continuation initial) second path finished ∧
      finished.regs.rax = (if second.regs.rax.toNat < 10 then second.regs.rdx else second.regs.rcx) ∧
      finished.regs.rsp = initial.regs.rsp + 8#64 ∧ finished.rip = continuation initial ∧ Nonvolatile initial finished ∧
      (∀ p, ¬(stack initial).Contains p → ¬(tableLoan initial).Contains p →
        ¬(refreshLoan initial).Contains p → finished.mem.read p = initial.mem.read p) ∧
      (∀ p, ¬(stack initial).Contains p → ¬(⟨finished.regs.rax,448⟩ : Region).Contains p →
        ¬(refreshLoan initial).Contains p → finished.mem.read p = initial.mem.read p) ∧ path.length ≤ 916 ∧ Rollback initial finished := by
  have start := count_second_return_cursor entry run equalDone done bucketDone accepted fitsDone sp mem second pc secondLive secondMem
  obtain ⟨before, path, cursor, slot, _, selectLength⟩ := start.replacementReady entry
  have prior : ∀ p, AboveFrame initial p → (replacementReady initial second).mem.read p = child.mem.read p := by
    intro p hp
    exact replacement_ready_above entry run equalDone done bucketDone accepted fitsDone sp mem secondMem hp
  by_cases empty : (replacementReady initial second).regs.r12 = 0#64
  · have stack : (replacementReady initial second).regs.rsp = initial.regs.rsp - 88#64 := by
      by_cases small : second.regs.rax.toNat < 10 <;>
        simpa [replacementReady, replacementChoice, small, secondCountCompared, secondCountSaved, movePC,
          Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView_q] using secondSp
    obtain ⟨finished, tail, execution, result, resultStack, rip, kept, unchanged, nullLength⟩ := native_null_slot_completed entry run cursor empty stack prior
    refine ⟨finished, _, path.append execution, result.trans (empty.symm.trans slot), resultStack, rip, kept, ?_, ?_, ?_, ?_⟩
    all_goals try
      intro p away _ _
      rw [unchanged]
      have base := count_second_mem_outside entry run equalDone done bucketDone accepted fitsDone sp mem away
      rw [← secondMem] at base
      by_cases small : second.regs.rax.toNat < 10 <;>
        simpa [replacementReady, replacementChoice, small, secondCountCompared, secondCountSaved,
          movePC, Cpu.setRip] using base
    · simp only [List.length_append, nullLength]; omega
    · intro _ p away
      rw [unchanged]
      have base := count_second_mem_outside entry run equalDone done bucketDone accepted fitsDone sp mem away
      rw [← secondMem] at base
      by_cases small : second.regs.rax.toNat < 10 <;>
        simpa [replacementReady, replacementChoice, small, secondCountCompared, secondCountSaved,
          movePC, Cpu.setRip] using base
  · have facts := replacement_zero_ready entry run equalDone done bucketDone accepted fitsDone complete sp alive mem
        completeSecond secondSp secondLive secondMem value empty
    have base := replacement_ready_scratch entry run equalDone done bucketDone accepted fitsDone complete sp alive mem completeSecond
    have source := replacement_ready_enr entry run equalDone done bucketDone accepted fitsDone complete sp alive mem completeSecond
    have record := replacement_ready_record entry run equalDone done bucketDone accepted fitsDone complete sp alive mem completeSecond
    obtain ⟨finished, tail, execution, result, resultStack, rip, kept, frame, slotFrame, timerResult, payload, installBound, _⟩ := native_install_completed entry run facts cursor base source record prior
    refine ⟨finished, _, path.append execution, result.trans slot, resultStack, rip, kept, ?_, ?_, ?_, ?_⟩
    · intro p away table timer
      rw [frame p away table timer]
      have base := count_second_mem_outside entry run equalDone done bucketDone accepted fitsDone sp mem away
      rw [← secondMem] at base
      by_cases small : second.regs.rax.toNat < 10 <;>
        simpa [replacementReady, replacementChoice, small, secondCountCompared, secondCountSaved,
          movePC, Cpu.setRip] using base
    · intro p away selected timer
      rw [result] at selected
      rw [slotFrame p away selected timer]
      have base := count_second_mem_outside entry run equalDone done bucketDone accepted fitsDone sp mem away
      rw [← secondMem] at base
      by_cases small : second.regs.rax.toNat < 10 <;>
        simpa [replacementReady, replacementChoice, small, secondCountCompared, secondCountSaved,
          movePC, Cpu.setRip] using base
    · simp only [List.length_append]; omega
    · intro rejected
      exact False.elim (empty (result.symm.trans rejected))

theorem native_count_selection_completed {g : Grants} {initial child final found result last counted : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access}
    {fs : List Discv5.IPFits.X86_64.Access} {ct : List Discv5.Model.NodeCount.X86_64.Observation}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct)
    (pc : counted.rip = sitePC initial.rip ⟨58, by decide⟩) (alive : counted.ms = none)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64) (mem : counted.mem = (countCallState initial last).mem)
    (value : Discv5.Requirements.NodeCount.X86_64.returnValues counted = expectedCount initial result.regs.rax 1) :
    ∃ finished path, Replay initial.rip (continuation initial) counted path finished ∧
      finished.regs.rsp = initial.regs.rsp + 8#64 ∧ finished.rip = continuation initial ∧ Nonvolatile initial finished ∧
      (∀ p, ¬(stack initial).Contains p → ¬(tableLoan initial).Contains p →
        ¬(refreshLoan initial).Contains p → finished.mem.read p = initial.mem.read p) ∧
      (∀ p, ¬(stack initial).Contains p → ¬(⟨finished.regs.rax,448⟩ : Region).Contains p →
        ¬(refreshLoan initial).Contains p → finished.mem.read p = initial.mem.read p) ∧ path.length ≤ 8888 := by
  by_cases small : counted.regs.rax.toNat < 16
  · obtain ⟨finished, path, run, _, stack, rip, kept, frame, slotFrame, selectedBound, _⟩ := native_first_selection entry run equalDone done bucketDone
      accepted fitsDone complete pc alive sp mem value small
    exact ⟨finished, path, run, stack, rip, kept, frame, slotFrame, by omega⟩
  · have start := count_return_cursor entry run equalDone done bucketDone accepted fitsDone counted pc alive mem
    obtain ⟨before, prep, cursor, prepLength⟩ := start.countSecondPrepare entry small
    have call := cursor.nativeSecondCountCall entry
    obtain ⟨second, st, completeSecond, childBound, valueSecond, pcSecond, aliveSecond, spSecond, memSecond⟩ :=
      count_second_completed entry run equalDone done bucketDone accepted fitsDone complete sp alive mem
    have pcEntry := (count_second_registers entry run equalDone done bucketDone accepted fitsDone complete sp).2.2.2.2.1
    have child : Discv5.Model.NodeCount.X86_64.Replay (childPC initial.rip .count)
        (countSecondCallState initial counted) st second := by rw [← pcEntry]; exact completeSecond.1
    obtain ⟨steps, native, liftLength⟩ := inline_count entry child
    have ref := valueSecond.trans (count_second_result entry run equalDone done bucketDone accepted fitsDone complete sp alive mem)
    obtain ⟨finished, tail, finish, _, stack, rip, kept, frame, slotFrame, selectedBound, _⟩ := native_replacement_selection entry run equalDone done bucketDone
      accepted fitsDone complete sp alive mem completeSecond pcSecond aliveSecond spSecond memSecond ref
    refine ⟨finished, _, ((prep.append call).append native).append finish, stack, rip, kept, frame, slotFrame, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil, prepLength, liftLength]
    change st.length ≤ 7965 at childBound
    omega

theorem native_new_admission_completed {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs) :
    ∃ finished path, Replay initial.rip (continuation initial) last path finished ∧
      finished.regs.rsp = initial.regs.rsp + 8#64 ∧ finished.rip = continuation initial ∧ Nonvolatile initial finished ∧
      (∀ p, ¬(stack initial).Contains p → ¬(tableLoan initial).Contains p →
        ¬(refreshLoan initial).Contains p → finished.mem.read p = initial.mem.read p) ∧
      (∀ p, ¬(stack initial).Contains p → ¬(⟨finished.regs.rax,448⟩ : Region).Contains p →
        ¬(refreshLoan initial).Contains p → finished.mem.read p = initial.mem.read p) ∧ path.length ≤ 16859 := by
  by_cases denied : last.regs.rax = 0#64
  · have ⟨test, _, _⟩ := fits_result_test entry run equalDone done bucketDone accepted fitsDone
    have branch := fits_decision entry run equalDone done bucketDone accepted fitsDone
    simp only [denied, if_pos] at branch
    let s := (fitsResultTest initial last).setRip (sitePC initial.rip ⟨109, by decide⟩)
    have prior : ∀ p, AboveFrame initial p → s.mem.read p = child.mem.read p := by
      intro p hp
      have away := above_disjoint entry hp
      exact fits_result_above entry run equalDone done bucketDone accepted fitsDone away.1 away.2.1 away.2.2
    have saved := saved_from_above entry run prior
    have sp : s.regs.rsp = initial.regs.rsp - 88#64 := (fits_return_frame entry run equalDone done bucketDone accepted fitsDone).2.2.1
    obtain ⟨tail, finished, execution, _, stack, rip, kept, memory, tailLength⟩ := retain_finish entry branch.2 sp saved.1 saved.2
    refine ⟨finished, _, (test.append branch.1).append execution, stack, rip, kept, ?_, ?_, ?_⟩
    all_goals try
      intro p away _ _
      rw [memory]
      change last.mem.read p = _
      exact (fits_return_frame entry run equalDone done bucketDone accepted fitsDone).2.2.2 p away
    · simp [tailLength]
  · obtain ⟨before, prep, cursor, prepLength⟩ := count_prepare entry run equalDone done bucketDone accepted fitsDone denied
    have call := native_count_call entry run equalDone done bucketDone accepted fitsDone denied
    obtain ⟨counted, ct, complete, childBound, value, pc, alive, sp, mem⟩ := count_completed entry run equalDone done bucketDone accepted fitsDone
    have pcEntry := (count_call_registers entry run equalDone done bucketDone accepted fitsDone).2.2.2.2
    have childRun : Discv5.Model.NodeCount.X86_64.Replay (childPC initial.rip .count)
        (countCallState initial last) ct counted := by rw [← pcEntry]; exact complete.1
    obtain ⟨steps, native, liftLength⟩ := inline_count entry childRun
    have ref := value.trans (count_result entry run equalDone done bucketDone accepted fitsDone)
    obtain ⟨finished, tail, finish, stack, rip, kept, frame, slotFrame, selectionBound⟩ := native_count_selection_completed entry run equalDone done bucketDone
      accepted fitsDone complete pc alive sp mem ref
    refine ⟨finished, _, ((prep.append call).append native).append finish, stack, rip, kept, frame, slotFrame, ?_⟩
    simp only [List.length_append, List.length_cons, List.length_nil, prepLength, liftLength]
    change ct.length ≤ 7965 at childBound
    omega

theorem native_absent_completed {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (absent : findIndex initial enr = none) :
    ∃ finished path, Replay initial.rip (continuation initial) found path finished ∧
      finished.regs.rsp = initial.regs.rsp + 8#64 ∧ finished.rip = continuation initial ∧ Nonvolatile initial finished ∧
      (∀ p, ¬(stack initial).Contains p → ¬(tableLoan initial).Contains p →
        ¬(refreshLoan initial).Contains p → finished.mem.read p = initial.mem.read p) ∧
      (∀ p, ¬(stack initial).Contains p → ¬(⟨finished.regs.rax,448⟩ : Region).Contains p →
        ¬(refreshLoan initial).Contains p → finished.mem.read p = initial.mem.read p) ∧ path.length ≤ 121343 := by
  obtain ⟨before, prep, cursor, prepLength⟩ := bucket_prepare entry run equalDone done absent
  have call := native_bucket_call entry run equalDone done absent
  obtain ⟨bucket, childTrace, steps, bucketDone, nativeBucket, _, bucketBound, _, _, _, _, _⟩ :=
    native_bucket_completed entry run equalDone done
  obtain ⟨setup, prepFits, fitCursor, fitsPrepLength⟩ := fits_prepare entry run equalDone done bucketDone
  have callFits := native_fits_call entry run equalDone done bucketDone
  obtain ⟨last, fitTrace, nativeTrace, fitsDone, nativeFits, _, fitsBound, _, _, _, _, _⟩ :=
    native_fits_completed entry run equalDone done bucketDone accepted
  obtain ⟨finished, tail, finish, stack, rip, kept, frame, slotFrame, admittedBound⟩ := native_new_admission_completed entry run equalDone done bucketDone accepted fitsDone
  refine ⟨finished, _, (((((prep.append call).append nativeBucket).append prepFits).append callFits).append nativeFits).append finish, stack, rip, kept, frame, slotFrame, ?_⟩
  simp only [List.length_append, List.length_cons, List.length_nil, prepLength, fitsPrepLength]
  change nativeTrace.length ≤ 104412 at fitsBound
  omega

end Discv5.NodeAdd.X86_64
