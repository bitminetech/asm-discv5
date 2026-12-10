import Proofs.Discv5NodeAddX86_64SlotDecision
import Equal.Discv5ZeroX86_64

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

/-- Intermediate facts to be derived from the selected-slot execution. -/
structure ZeroReady (initial ready : Cpu) : Prop where
  live : ready.ms = none
  stackPointer : ready.regs.rsp = initial.regs.rsp - 88#64
  direction : ready.flags.df = false
  frame : ∀ p, ¬(stack initial).Contains p → ready.mem.read p = initial.mem.read p
  slot : ∃ i < 442, ready.regs.r12 = slotAddress (view initial) i

def zeroAuthority (g : Grants) : Discv5.Zero.X86_64.Grants := ⟨g.exec, g.read, g.write⟩

theorem zero_call_registers {initial ready : Cpu} (facts : ZeroReady initial ready) :
    (zeroCallState initial ready).regs.rdi = ready.regs.r12 ∧
    (zeroCallState initial ready).regs.rsi = 448#64 ∧
    (zeroCallState initial ready).regs.rsp = initial.regs.rsp - 96#64 ∧
    (zeroCallState initial ready).rip = childPC initial.rip .zero ∧
    (zeroCallState initial ready).flags.df = false ∧ (zeroCallState initial ready).ms = none := by
  simp [zeroCallState, zeroArg2, zeroArg1, selectedSlotState, slotTested, slotZeroed,
    testRegister, zeroRegister, movePC, Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
    Value.writeView_q, Value.trunc, Size.mask, Flags.logic, Flags.fromResult, facts.stackPointer, facts.direction,
    facts.live, BitVec.sub_sub]

theorem zero_call_return (initial ready : Cpu) :
    Discv5.Zero.X86_64.continuation (zeroCallState initial ready) = sitePC initial.rip ⟨78, by decide⟩ := by
  unfold Discv5.Zero.X86_64.continuation zeroCallState
  change (((zeroArg2 initial ready).mem.writeSize .q ((zeroArg2 initial ready).regs.rsp - 8#64)
    (sitePC initial.rip ⟨78, by decide⟩)).readSize .q ((zeroArg2 initial ready).regs.rsp - 8#64)) = _
  exact Discv5.Bucket.X86_64.read_write_word _ _ _

theorem zero_mem_outside {g : Grants} {initial ready : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {p : Address} (outside : ¬(stack initial).Contains p) :
    (zeroCallState initial ready).mem.read p = initial.mem.read p := by
  change (((zeroArg2 initial ready).mem.writeSize .q ((zeroArg2 initial ready).regs.rsp - 8#64) _).read p) = _
  have sp : (zeroArg2 initial ready).regs.rsp = initial.regs.rsp - 88#64 := by
    change ready.regs.rsp = _; exact facts.stackPointer
  rw [sp, BitVec.sub_sub]
  change ((ready.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [Discv5.Bucket.X86_64.writeN_outside]
  · exact facts.frame p outside
  · intro j hj eq
    apply outside
    have h := Discv5.Bucket.X86_64.offset_in
      (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).1 hj
    exact (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).2 _ (by
      simpa [stackSlice] using eq ▸ h)

theorem zero_call_image {g : Grants} {initial ready : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) :
    Discv5.Zero.X86_64.ImageLoaded (childPC initial.rip .zero) (zeroCallState initial ready).mem := by
  have original := entry.zeroImage
  unfold Discv5.Zero.X86_64.ImageLoaded Discv5.Zero.X86_64.memoryImage at original ⊢
  rw [← original]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  apply zero_mem_outside entry facts
  intro hit
  have member : childCode initial .zero ∈ codeRegions initial := by simp [codeRegions]
  have ne : childCode initial .zero ≠ stack initial := by
    intro eq; have h := congrArg Region.size eq; change Discv5.Zero.X86_64.image.length = 192 at h
    simp [Discv5.Zero.X86_64.image] at h
  apply entry.stackSeparate _ (List.mem_append_right _ member) ne _ hit
  exact Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (List.mem_range.mp hi)

theorem zero_slot_region {g : Grants} {initial ready : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) :
    (⟨ready.regs.r12,448⟩ : Region).Valid ∧
    ∀ p, (⟨ready.regs.r12,448⟩ : Region).Contains p → (tableLoan initial).Contains p := by
  obtain ⟨i, fit, slot⟩ := facts.slot
  have member : tableLoan initial ∈ writeRegions initial := by simp [writeRegions]
  have within := forward_slice (tableLoan initial) (entry.writeValid _ member) (448*i) 448 (by omega)
    (by change 448*i + 448 ≤ 442*448; omega)
  simpa [slot, slotAddress, view, Discv5.Reference.NodeCount.slotAddress, tableLoan,
    Discv5.Reference.NodeCount.slotSize] using within

theorem zero_return_outside {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    ¬ (childCode initial .zero).Contains (sitePC initial.rip ⟨78, by decide⟩) := by
  intro hit
  have low := entry.codeBelow
  have caller : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have high : initial.rip.toNat + 449 ≤ 2^64 := entry.codeValid _ caller
  have ret : (sitePC initial.rip ⟨78, by decide⟩).toNat = initial.rip.toNat + 283 := by
    change (initial.rip + 283#64).toNat = _
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  have base : (childPC initial.rip .zero).toNat = initial.rip.toNat - 8528 := by
    change (initial.rip - 8528#64).toNat = _
    rw [BitVec.toNat_sub_of_le (by change 8528 ≤ initial.rip.toNat; omega)]
    rfl
  change (childPC initial.rip .zero).toNat ≤ (sitePC initial.rip ⟨78, by decide⟩).toNat ∧
    (sitePC initial.rip ⟨78, by decide⟩).toNat < (childPC initial.rip .zero).toNat + Discv5.Zero.X86_64.image.length at hit
  rw [base, ret] at hit
  have size : Discv5.Zero.X86_64.image.length = 11 := by decide +kernel
  omega

theorem zero_entry {g : Grants} {initial ready : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) :
    Discv5.Zero.X86_64.Entry (zeroAuthority g) (zeroCallState initial ready) := by
  have regs := zero_call_registers facts
  have slot := zero_slot_region entry facts
  have codeMember : childCode initial .zero ∈ codeRegions initial := by simp [codeRegions]
  have callerMember : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have stackMember : stack initial ∈ readRegions initial := by simp [readRegions]
  have tableMember : tableLoan initial ∈ writeRegions initial := by simp [writeRegions]
  have returnPart := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have retInside : (callerCode initial).Contains (sitePC initial.rip ⟨78, by decide⟩) := by
    have h := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ callerMember) (show 283 < 449 by decide)
    simpa [sitePC, offsets, callerCode] using h
  have retPermit := entry.codeGrant _ callerMember _ retInside
  have ce : Discv5.Zero.X86_64.codeExtent (zeroCallState initial ready) = childCode initial .zero := by
    simp [Discv5.Zero.X86_64.codeExtent, childCode, childExtent, regs]
  have oe : Discv5.Zero.X86_64.outputExtent (zeroCallState initial ready) = ⟨ready.regs.r12,448⟩ := by
    simp [Discv5.Zero.X86_64.outputExtent, regs]
  have re : Discv5.Zero.X86_64.returnSlot (zeroCallState initial ready) = stackSlice initial 96 8 := by
    simp [Discv5.Zero.X86_64.returnSlot, stackSlice, regs]
  refine ⟨?_, regs.2.2.2.2.2, regs.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [regs.2.2.2.1]; exact zero_call_image entry facts
  · rw [ce]; exact entry.codeValid _ codeMember
  · rw [oe]; exact slot.1
  · rw [re]; exact returnPart.1
  · rw [ce, oe]
    intro p cp op
    exact entry.portableSeparate (tableLoan initial) (by simp) (childCode initial .zero)
      (List.mem_append_right _ codeMember) p (slot.2 p op) cp
  · rw [re, oe]
    intro p rp op
    exact entry.portableSeparate (tableLoan initial) (by simp) (stack initial)
      (List.mem_append_left _ (by simp)) p (slot.2 p op) (returnPart.2 p rp)
  · rw [regs.2.2.1]
    have original := entry.stackAlign
    have low := entry.stackLower
    rw [BitVec.toNat_sub_of_le (by change 96 ≤ initial.regs.rsp.toNat; omega)]
    change (initial.regs.rsp.toNat - 96) % 16 = 8
    omega
  · rw [zero_call_return]; exact retPermit.2
  · rw [zero_call_return]; exact retPermit.1
  · rw [ce, zero_call_return]; exact zero_return_outside entry
  · rw [ce]; exact entry.codeGrant _ codeMember
  · rw [oe]
    intro p hp
    exact entry.writeGrant _ tableMember p (slot.2 p hp)
  · rw [re]
    intro p hp
    exact entry.readGrant _ stackMember p (returnPart.2 p hp)

theorem free_address_slot (initial : Cpu) (bucket kind : Address) {p : Address}
    (value : p = Discv5.Reference.NodeCount.resultAddress (tableBase initial) (countView initial bucket kind).free)
    (nonzero : p ≠ 0#64) : ∃ i < 442, p = slotAddress (view initial) i := by
  cases free : (countView initial bucket kind).free with
  | none => simp [free, Discv5.Reference.NodeCount.resultAddress] at value; exact False.elim (nonzero value)
  | some i =>
    have fit := (Discv5.NodeAdd.free_index (table := view initial) (bucket := bucket) (kind := kind) free).1
    refine ⟨i, fit, ?_⟩
    simpa [free, Discv5.Reference.NodeCount.resultAddress, slotAddress, view] using value

theorem oldest_address_slot (initial : Cpu) (bucket kind : Address) {p : Address}
    (value : p = Discv5.Reference.NodeCount.resultAddress (tableBase initial) (countView initial bucket kind).oldest)
    (nonzero : p ≠ 0#64) : ∃ i < 442, p = slotAddress (view initial) i := by
  cases old : (countView initial bucket kind).oldest with
  | none => simp [old, Discv5.Reference.NodeCount.resultAddress] at value; exact False.elim (nonzero value)
  | some i =>
    have fit := (Discv5.NodeAdd.oldest_index (table := view initial) (bucket := bucket) (kind := kind) old).1
    refine ⟨i, fit, ?_⟩
    simpa [old, Discv5.Reference.NodeCount.resultAddress, slotAddress, view] using value

theorem first_zero_ready {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)



    {counted : Cpu} {ct : List Discv5.Model.NodeCount.X86_64.Observation}
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64) (alive : counted.ms = none)
    (mem : counted.mem = (countCallState initial last).mem)
    (value : Discv5.Requirements.NodeCount.X86_64.returnValues counted = expectedCount initial result.regs.rax 1)
    (nonzero : counted.regs.rdx ≠ 0#64) : ZeroReady initial (firstReady initial counted) := by
  have regs := count_return_registers entry run equalDone done bucketDone accepted fitsDone complete
  have address := congrArg Prod.fst (congrArg Prod.snd value)
  change counted.regs.rdx = Discv5.Reference.NodeCount.resultAddress (tableBase initial)
    (countView initial result.regs.rax 1).free at address
  have slot := free_address_slot initial result.regs.rax 1 address nonzero
  have readySlot : (firstReady initial counted).regs.r12 = counted.regs.rdx := by
    simp [firstReady, firstTyped, availableFirst, countCompared, countSaved, movePC,
      Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView_q]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [firstReady, firstTyped, availableFirst, countCompared, countSaved, movePC,
      Cpu.setRip, Cpu.setReg] using alive
  · simpa [firstReady, firstTyped, availableFirst, countCompared, countSaved, movePC,
      Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView_q] using sp
  · simpa [firstReady, firstTyped, availableFirst, countCompared, countSaved, movePC,
      Cpu.setRip, Cpu.setReg, Flags.sub, Flags.fromResult] using regs.2.2.2.2
  · intro p outside
    change counted.mem.read p = initial.mem.read p
    rw [mem]
    exact count_mem_outside entry run equalDone done bucketDone accepted fitsDone outside
  · rw [readySlot]; exact slot

theorem replacement_zero_ready {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    {counted : Cpu} {ct : List Discv5.Model.NodeCount.X86_64.Observation}
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64)
    (live : counted.ms = none) (mem : counted.mem = (countCallState initial last).mem)

    {second : Cpu} {st : List Discv5.Model.NodeCount.X86_64.Observation}
    (completeSecond : Discv5.Requirements.NodeCount.X86_64.Completed (countSecondCallState initial counted) second st)
    (secondSp : second.regs.rsp = initial.regs.rsp - 88#64) (secondLive : second.ms = none)
    (secondMem : second.mem = (countSecondCallState initial counted).mem)
    (value : Discv5.Requirements.NodeCount.X86_64.returnValues second = expectedCount initial result.regs.rax 2)
    (nonzero : (replacementReady initial second).regs.r12 ≠ 0#64) : ZeroReady initial (replacementReady initial second) := by
  have ce := count_second_entry entry run equalDone done bucketDone accepted fitsDone complete sp live mem
  have abi := X86_64.discv5_node_count.equal.abi (countAuthority g) _ _ _ ce completeSecond
  have direction := congrArg (fun c : Cpu => c.flags.df) abi.2.1
  change second.flags.df = (countSecondCallState initial counted).flags.df at direction
  have clear := direction.trans ce.directionClear
  have addrFree := congrArg Prod.fst (congrArg Prod.snd value)
  change second.regs.rdx = Discv5.Reference.NodeCount.resultAddress (tableBase initial)
    (countView initial result.regs.rax 2).free at addrFree
  have addrOld := congrArg Prod.snd (congrArg Prod.snd value)
  change second.regs.rcx = Discv5.Reference.NodeCount.resultAddress (tableBase initial)
    (countView initial result.regs.rax 2).oldest at addrOld
  have readySlot : (replacementReady initial second).regs.r12 =
      if second.regs.rax.toNat < 10 then second.regs.rdx else second.regs.rcx := by
    by_cases small : second.regs.rax.toNat < 10 <;>
      simp [replacementReady, replacementChoice, small, secondCountCompared, secondCountSaved,
        movePC, Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView_q]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · by_cases small : second.regs.rax.toNat < 10 <;>
      simpa [replacementReady, replacementChoice, small, secondCountCompared, secondCountSaved,
        movePC, Cpu.setRip, Cpu.setReg] using secondLive
  · by_cases small : second.regs.rax.toNat < 10 <;>
      simpa [replacementReady, replacementChoice, small, secondCountCompared, secondCountSaved,
        movePC, Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView_q] using secondSp
  · by_cases small : second.regs.rax.toNat < 10 <;>
      simpa [replacementReady, replacementChoice, small, secondCountCompared, secondCountSaved,
        movePC, Cpu.setRip, Cpu.setReg, Flags.sub, Flags.fromResult] using clear
  · intro p outside
    have frame := count_second_mem_outside entry run equalDone done bucketDone accepted fitsDone sp mem outside
    by_cases small : second.regs.rax.toNat < 10 <;>
      simpa [replacementReady, replacementChoice, small, secondCountCompared, secondCountSaved,
        movePC, Cpu.setRip, Cpu.setReg, secondMem] using frame
  · rw [readySlot] at nonzero ⊢
    by_cases small : second.regs.rax.toNat < 10
    · simp only [small, if_pos] at nonzero ⊢
      exact free_address_slot initial result.regs.rax 2 addrFree nonzero
    · simp only [small, if_false] at nonzero ⊢
      exact oldest_address_slot initial result.regs.rax 2 addrOld nonzero

theorem first_ready_scratch {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)



    {counted : Cpu} {ct : List Discv5.Model.NodeCount.X86_64.Observation}
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct) :
    (firstReady initial counted).regs.r15 = scratchBase initial := by
  have regs := count_return_registers entry run equalDone done bucketDone accepted fitsDone complete
  simpa [firstReady, firstTyped, availableFirst, countCompared, countSaved, movePC,
    Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView_q] using regs.1

theorem replacement_ready_scratch {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    {counted : Cpu} {ct : List Discv5.Model.NodeCount.X86_64.Observation}
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64)
    (live : counted.ms = none) (mem : counted.mem = (countCallState initial last).mem)

    {second : Cpu} {st : List Discv5.Model.NodeCount.X86_64.Observation}
    (completeSecond : Discv5.Requirements.NodeCount.X86_64.Completed (countSecondCallState initial counted) second st) :
    (replacementReady initial second).regs.r15 = scratchBase initial := by
  have ce := count_second_entry entry run equalDone done bucketDone accepted fitsDone complete sp live mem
  have abi := X86_64.discv5_node_count.equal.abi (countAuthority g) _ _ _ ce completeSecond
  have reg := congrArg (fun c : Cpu => c.regs.r15) abi.2.1
  have first := count_return_registers entry run equalDone done bucketDone accepted fitsDone complete
  have scratch : second.regs.r15 = scratchBase initial := by
    simp [Discv5.Model.NodeCount.X86_64.protectedState, Discv5.Model.NodeCount.X86_64.keptRegs,
      countSecondCallState, countSecondArg3, countSecondArg2, countSecondArg1, fullBucketState,
      countCompared, countSaved, movePC, Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
      Value.writeView_q, first.1] at reg
    exact reg
  by_cases small : second.regs.rax.toNat < 10 <;>
    simpa [replacementReady, replacementChoice, small, secondCountCompared, secondCountSaved,
      movePC, Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView_q] using scratch

theorem first_ready_enr {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)



    {counted : Cpu} {ct : List Discv5.Model.NodeCount.X86_64.Observation}
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct) :
    (firstReady initial counted).regs.rbx = enrBase initial := by
  have regs := count_return_registers entry run equalDone done bucketDone accepted fitsDone complete
  simpa [firstReady, firstTyped, availableFirst, countCompared, countSaved, movePC,
    Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView_q] using regs.2.2.1

theorem replacement_ready_enr {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    {counted : Cpu} {ct : List Discv5.Model.NodeCount.X86_64.Observation}
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64)
    (live : counted.ms = none) (mem : counted.mem = (countCallState initial last).mem)

    {second : Cpu} {st : List Discv5.Model.NodeCount.X86_64.Observation}
    (completeSecond : Discv5.Requirements.NodeCount.X86_64.Completed (countSecondCallState initial counted) second st) :
    (replacementReady initial second).regs.rbx = enrBase initial := by
  have ce := count_second_entry entry run equalDone done bucketDone accepted fitsDone complete sp live mem
  have abi := X86_64.discv5_node_count.equal.abi (countAuthority g) _ _ _ ce completeSecond
  have reg := congrArg (fun c : Cpu => c.regs.rbx) abi.2.1
  have first := count_return_registers entry run equalDone done bucketDone accepted fitsDone complete
  have scratch : second.regs.rbx = enrBase initial := by
    simp [Discv5.Model.NodeCount.X86_64.protectedState, Discv5.Model.NodeCount.X86_64.keptRegs,
      countSecondCallState, countSecondArg3, countSecondArg2, countSecondArg1, fullBucketState,
      countCompared, countSaved, movePC, Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
      Value.writeView_q, first.2.2.1] at reg
    exact reg
  by_cases small : second.regs.rax.toNat < 10 <;>
    simpa [replacementReady, replacementChoice, small, secondCountCompared, secondCountSaved,
      movePC, Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView_q] using scratch

theorem first_ready_record {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)



    {counted : Cpu} {ct : List Discv5.Model.NodeCount.X86_64.Observation}
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct) :
    (firstReady initial counted).regs.rbp = recordBase initial := by
  have regs := count_return_registers entry run equalDone done bucketDone accepted fitsDone complete
  simpa [firstReady, firstTyped, availableFirst, countCompared, countSaved, movePC,
    Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView_q] using regs.2.2.2.1

theorem replacement_ready_record {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    {counted : Cpu} {ct : List Discv5.Model.NodeCount.X86_64.Observation}
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64)
    (live : counted.ms = none) (mem : counted.mem = (countCallState initial last).mem)

    {second : Cpu} {st : List Discv5.Model.NodeCount.X86_64.Observation}
    (completeSecond : Discv5.Requirements.NodeCount.X86_64.Completed (countSecondCallState initial counted) second st) :
    (replacementReady initial second).regs.rbp = recordBase initial := by
  have ce := count_second_entry entry run equalDone done bucketDone accepted fitsDone complete sp live mem
  have abi := X86_64.discv5_node_count.equal.abi (countAuthority g) _ _ _ ce completeSecond
  have reg := congrArg (fun c : Cpu => c.regs.rbp) abi.2.1
  have first := count_return_registers entry run equalDone done bucketDone accepted fitsDone complete
  have scratch : second.regs.rbp = recordBase initial := by
    simp [Discv5.Model.NodeCount.X86_64.protectedState, Discv5.Model.NodeCount.X86_64.keptRegs,
      countSecondCallState, countSecondArg3, countSecondArg2, countSecondArg1, fullBucketState,
      countCompared, countSaved, movePC, Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
      Value.writeView_q, first.2.2.2.1] at reg
    exact reg
  by_cases small : second.regs.rax.toNat < 10 <;>
    simpa [replacementReady, replacementChoice, small, secondCountCompared, secondCountSaved,
      movePC, Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView_q] using scratch

end Discv5.NodeAdd.X86_64
