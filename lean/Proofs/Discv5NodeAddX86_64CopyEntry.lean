import Proofs.Discv5NodeAddX86_64CopyLift

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

/-- Facts to derive from the completed zero and timer executions. -/
structure Copy1Ready (initial ready final : Cpu) : Prop where
  live : (timerReady initial ready final).ms = none
  direction : (timerReady initial ready final).flags.df = false
  stackPointer : (timerReady initial ready final).regs.rsp = initial.regs.rsp - 88#64
  slot : (timerReady initial ready final).regs.r12 = ready.regs.r12
  source : (timerReady initial ready final).regs.rbx = enrBase initial
  frame : ∀ p, ¬(stack initial).Contains p → ¬(tableLoan initial).Contains p →
    ¬(refreshLoan initial).Contains p → (timerReady initial ready final).mem.read p = initial.mem.read p

def copyAuthority (g : Grants) : Discv5.Copy.X86_64.Grants := ⟨g.exec, g.read, g.write⟩

theorem copy1_registers {initial ready final : Cpu} (facts : Copy1Ready initial ready final) :
    (copy1Call initial ready final).regs.rdi = ready.regs.r12 ∧
    (copy1Call initial ready final).regs.rsi = enrBase initial ∧
    (copy1Call initial ready final).regs.rdx = 32#64 ∧
    (copy1Call initial ready final).regs.rsp = initial.regs.rsp - 96#64 ∧
    (copy1Call initial ready final).rip = childPC initial.rip .copy ∧
    (copy1Call initial ready final).flags.df = false ∧ (copy1Call initial ready final).ms = none := by
  simp [copy1Call, copy1Arg3, copy1Arg2, copy1Arg1, movePC, Cpu.push, Cpu.setRip, Cpu.setReg,
    Regs.get, Regs.set, Value.writeView_q, Value.trunc, Size.mask, facts.slot, facts.source,
    facts.stackPointer, facts.direction, facts.live, BitVec.sub_sub]

theorem copy1_return (initial ready final : Cpu) :
    Discv5.Copy.X86_64.continuation (copy1Call initial ready final) = sitePC initial.rip ⟨92, by decide⟩ := by
  unfold Discv5.Copy.X86_64.continuation copy1Call
  change (((copy1Arg3 initial ready final).mem.writeSize .q ((copy1Arg3 initial ready final).regs.rsp - 8#64)
    (sitePC initial.rip ⟨92, by decide⟩)).readSize .q ((copy1Arg3 initial ready final).regs.rsp - 8#64)) = _
  exact Discv5.Bucket.X86_64.read_write_word _ _ _

theorem copy1_mem_frame {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : Copy1Ready initial ready final) {p : Address} (outsideStack : ¬(stack initial).Contains p)
    (outsideTable : ¬(tableLoan initial).Contains p) (outsideTimer : ¬(refreshLoan initial).Contains p) :
    (copy1Call initial ready final).mem.read p = initial.mem.read p := by
  change (((copy1Arg3 initial ready final).mem.writeSize .q ((copy1Arg3 initial ready final).regs.rsp - 8#64) _).read p) = _
  have sp : (copy1Arg3 initial ready final).regs.rsp = initial.regs.rsp - 88#64 := by
    change (timerReady initial ready final).regs.rsp = _; exact facts.stackPointer
  rw [sp, BitVec.sub_sub]
  change (((timerReady initial ready final).mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [Discv5.Bucket.X86_64.writeN_outside]
  · exact facts.frame p outsideStack outsideTable outsideTimer
  · intro i hi eq
    apply outsideStack
    have h := Discv5.Bucket.X86_64.offset_in
      (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).1 hi
    exact (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).2 _ (by
      simpa [stackSlice] using eq ▸ h)

theorem timer_ready_frame {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace)
    {p : Address} (outsideStack : ¬(stack initial).Contains p)
    (outsideTable : ¬(tableLoan initial).Contains p) (outsideTimer : ¬(refreshLoan initial).Contains p) :
    (timerReady initial ready final).mem.read p = initial.mem.read p := by
  have frame := slot_fresh_frame entry facts complete outsideTable outsideStack
  by_cases zero : currentTimer initial ready final = 0#64
  · simp only [timerReady, zero, if_pos]
    change (((slotFreshWrite initial ready final).mem.writeN (stateBase initial+168#64) _ 8).read p) = _
    rw [Discv5.Bucket.X86_64.writeN_outside]
    · exact frame
    · intro i hi eq
      apply outsideTimer
      have region : refreshLoan initial ∈ writeRegions initial := by simp [writeRegions]
      exact eq ▸ Discv5.Bucket.X86_64.offset_in (entry.writeValid _ region) hi
  · simp only [timerReady, zero, if_false]
    change (slotFreshWrite initial ready final).mem.read p = _
    exact frame

theorem copy1_ready {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) final trace)
    (slot : final.regs.r12 = ready.regs.r12) (source : final.regs.rbx = enrBase initial)
    (sp : final.regs.rsp = initial.regs.rsp - 88#64) (df : final.flags.df = false)
    (alive : final.ms = none) : Copy1Ready initial ready final := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases zero : currentTimer initial ready final = 0#64 <;>
      simpa [timerReady, zero, timerUpdated, timerIncrement, timerZeroBranch, timerCompared, timerContext,
        slotFreshWrite, slotTimeWrite, slotTimeLoad, slotBucketWrite, slotMarkerWrite, wordStore, byteStore,
        addRegister, movePC, Cpu.setRip, Cpu.setReg] using alive
  · by_cases zero : currentTimer initial ready final = 0#64 <;>
      simpa [timerReady, zero, timerUpdated, timerIncrement, timerZeroBranch, timerCompared, timerContext,
        slotFreshWrite, slotTimeWrite, slotTimeLoad, slotBucketWrite, slotMarkerWrite, wordStore, byteStore,
        addRegister, movePC, Cpu.setRip, Cpu.setReg, Flags.sub, Flags.fromResult, Flags.add] using df
  · by_cases zero : currentTimer initial ready final = 0#64 <;>
      simpa [timerReady, zero, timerUpdated, timerIncrement, timerZeroBranch, timerCompared, timerContext,
        slotFreshWrite, slotTimeWrite, slotTimeLoad, slotBucketWrite, slotMarkerWrite, wordStore, byteStore,
        addRegister, movePC, Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView_q] using sp
  · by_cases zero : currentTimer initial ready final = 0#64 <;>
      simpa [timerReady, zero, timerUpdated, timerIncrement, timerZeroBranch, timerCompared, timerContext,
        slotFreshWrite, slotTimeWrite, slotTimeLoad, slotBucketWrite, slotMarkerWrite, wordStore, byteStore,
        addRegister, movePC, Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView_q] using slot
  · by_cases zero : currentTimer initial ready final = 0#64 <;>
      simpa [timerReady, zero, timerUpdated, timerIncrement, timerZeroBranch, timerCompared, timerContext,
        slotFreshWrite, slotTimeWrite, slotTimeLoad, slotBucketWrite, slotMarkerWrite, wordStore, byteStore,
        addRegister, movePC, Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView_q] using source
  · intro p a b c
    exact timer_ready_frame entry facts complete a b c

theorem copy1_image {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : Copy1Ready initial ready final) :
    Discv5.Copy.X86_64.ImageLoaded (childPC initial.rip .copy) (copy1Call initial ready final).mem := by
  have original := entry.copyImage
  unfold Discv5.Copy.X86_64.ImageLoaded Discv5.Copy.X86_64.memoryImage at original ⊢
  rw [← original]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  apply copy1_mem_frame entry facts
  all_goals
    intro hit
    have member : childCode initial .copy ∈ codeRegions initial := by simp [codeRegions]
    have cp : (childCode initial .copy).Contains (childPC initial.rip .copy + BitVec.ofNat 64 i) :=
      Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (List.mem_range.mp hi)
    first
    | have ne : childCode initial .copy ≠ stack initial := by
        intro eq; have h := congrArg Region.size eq
        change Discv5.Copy.Image.x86_64.length = 192 at h
        simp [Discv5.Copy.Image.x86_64] at h
      exact entry.stackSeparate _ (List.mem_append_right _ member) ne _ hit cp
    | exact entry.portableSeparate (tableLoan initial) (by simp) (childCode initial .copy)
        (List.mem_append_right _ member) _ hit cp
    | exact entry.portableSeparate (refreshLoan initial) (by simp) (childCode initial .copy)
        (List.mem_append_right _ member) _ hit cp

theorem copy1_return_outside {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    ¬ (childCode initial .copy).Contains (sitePC initial.rip ⟨92, by decide⟩) := by
  intro hit
  have low := entry.codeBelow
  have caller : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have high : initial.rip.toNat + 449 ≤ 2^64 := entry.codeValid _ caller
  have ret : (sitePC initial.rip ⟨92, by decide⟩).toNat = initial.rip.toNat + 353 := by
    change (initial.rip + 353#64).toNat = _
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  have base : (childPC initial.rip .copy).toNat = initial.rip.toNat - 8544 := by
    change (initial.rip - 8544#64).toNat = _
    rw [BitVec.toNat_sub_of_le (by change 8544 ≤ initial.rip.toNat; omega)]
    rfl
  change (childPC initial.rip .copy).toNat ≤ (sitePC initial.rip ⟨92, by decide⟩).toNat ∧
    (sitePC initial.rip ⟨92, by decide⟩).toNat < (childPC initial.rip .copy).toNat + Discv5.Copy.Image.x86_64.length at hit
  rw [base, ret] at hit
  have size : Discv5.Copy.Image.x86_64.length = 9 := by decide +kernel
  omega

theorem copy1_entry {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy1Ready initial ready final) :
    Discv5.Copy.X86_64.Entry (copyAuthority g) (copy1Call initial ready final) := by
  have regs := copy1_registers facts
  have slot := zero_slot_region entry zeroFacts
  have codeMember : childCode initial .copy ∈ codeRegions initial := by simp [codeRegions]
  have callerMember : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have stackMember : stack initial ∈ readRegions initial := by simp [readRegions]
  have enrMember : enrInput initial ∈ readRegions initial := by simp [readRegions]
  have tableMember : tableLoan initial ∈ writeRegions initial := by simp [writeRegions]
  have returnPart := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have sourcePart := forward_slice (enrInput initial) (entry.readValid _ enrMember) 0 32 (by omega) (by simp [enrInput])
  have destPart := forward_slice (⟨ready.regs.r12,448⟩ : Region) slot.1 0 32 (by omega) (by change 0 + 32 ≤ 448; omega)
  have retInside : (callerCode initial).Contains (sitePC initial.rip ⟨92, by decide⟩) := by
    have h := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ callerMember) (show 353 < 449 by decide)
    simpa [sitePC, offsets, callerCode] using h
  have retPermit := entry.codeGrant _ callerMember _ retInside
  have ce : Discv5.Copy.X86_64.code (copy1Call initial ready final) = childCode initial .copy := by
    simp [Discv5.Copy.X86_64.code, childCode, childExtent, regs]
  have se : Discv5.Copy.X86_64.source (copy1Call initial ready final) = ⟨enrBase initial,32⟩ := by
    simp [Discv5.Copy.X86_64.source, regs]
  have de : Discv5.Copy.X86_64.destination (copy1Call initial ready final) = ⟨ready.regs.r12,32⟩ := by
    simp [Discv5.Copy.X86_64.destination, regs]
  have re : Discv5.Copy.X86_64.stack (copy1Call initial ready final) = stackSlice initial 96 8 := by
    simp [Discv5.Copy.X86_64.stack, stackSlice, regs]
  have src : (⟨enrBase initial,32⟩ : Region).Valid ∧ ∀ p, (⟨enrBase initial,32⟩ : Region).Contains p → (enrInput initial).Contains p := by
    simpa [enrInput] using sourcePart
  have dst : (⟨ready.regs.r12,32⟩ : Region).Valid ∧ ∀ p, (⟨ready.regs.r12,32⟩ : Region).Contains p → (tableLoan initial).Contains p := by
    refine ⟨?_, ?_⟩
    · simpa using destPart.1
    · intro p hp; exact slot.2 p (destPart.2 p (by simpa using hp))
  refine ⟨?_, regs.2.2.2.2.2.2, regs.2.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [regs.2.2.2.2.1]; exact copy1_image entry facts
  · rw [ce]; exact entry.codeValid _ codeMember
  · rw [se]; exact src.1
  · rw [de]; exact dst.1
  · rw [re]; exact returnPart.1
  · rw [se, de]; intro p sp dp
    exact entry.portableSeparate (tableLoan initial) (by simp) (enrInput initial)
      (List.mem_append_left _ (by simp)) p (dst.2 p dp) (src.2 p sp)
  · rw [ce, de]; intro p cp dp
    exact entry.portableSeparate (tableLoan initial) (by simp) (childCode initial .copy)
      (List.mem_append_right _ codeMember) p (dst.2 p dp) cp
  · rw [re, de]; intro p rp dp
    exact entry.portableSeparate (tableLoan initial) (by simp) (stack initial)
      (List.mem_append_left _ (by simp)) p (dst.2 p dp) (returnPart.2 p rp)
  · rw [regs.2.2.2.1]
    have original := entry.stackAlign
    have low := entry.stackLower
    rw [BitVec.toNat_sub_of_le (by change 96 ≤ initial.regs.rsp.toNat; omega)]
    change (initial.regs.rsp.toNat - 96) % 16 = 8
    omega
  · rw [copy1_return]; exact retPermit.2
  · rw [ce, copy1_return]; exact copy1_return_outside entry
  · rw [copy1_return]; exact retPermit.1
  · rw [ce]; intro p hp; exact (entry.codeGrant _ codeMember p hp).1
  · rw [se]; intro p hp; exact (entry.readGrant _ enrMember p (src.2 p hp)).1
  · rw [re]; intro p hp; exact (entry.readGrant _ stackMember p (returnPart.2 p hp)).1
  · rw [de]; intro p hp; exact (entry.writeGrant _ tableMember p (dst.2 p hp)).1

theorem copy1_completed {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy1Ready initial ready final) :
    ∃ (out : Cpu) (trace : List Discv5.Copy.X86_64.Observation) (events : List Access),
      Discv5.Copy.X86_64.Completed (copy1Call initial ready final) out trace ∧
      Replay initial.rip (continuation initial) (copy1Call initial ready final) events out ∧
      events.length = 36 ∧ out.rip = sitePC initial.rip ⟨92, by decide⟩ ∧ out.ms = none ∧
      out.regs.rsp = initial.regs.rsp - 88#64 ∧
      Discv5.Copy.X86_64.readBytes out.mem ready.regs.r12 32 =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes (copy1Call initial ready final).mem (enrBase initial) 32) := by
  have ce := copy1_entry entry zeroFacts facts
  have regs := copy1_registers facts
  obtain ⟨out, trace, complete, live, count⟩ := (X86_64.discv5_copy.equal.termination (copyAuthority g) _ ce).1
  have abi := X86_64.discv5_copy.equal.abi (copyAuthority g) _ _ _ ce complete
  have reference := X86_64.discv5_copy.equal.reference (copyAuthority g) _ _ _ ce complete
  have run := complete.1
  rw [regs.2.2.2.2.1] at run
  obtain ⟨events, lifted, length⟩ := inline_copy entry run
  have size : events.length = 36 := by rw [length, count, regs.2.2.1]; decide +kernel
  have sp : out.regs.rsp = initial.regs.rsp - 88#64 := by rw [abi.2.1, regs.2.2.2.1]; bv_decide
  refine ⟨out, trace, events, complete, lifted, size, abi.2.2.trans (copy1_return initial ready final), live, sp, ?_⟩
  simpa [regs.1, regs.2.1, regs.2.2.1] using reference.1

theorem copy1_return_cursor {g : Grants} {initial ready final out : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy1Ready initial ready final)
    {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (copy1Call initial ready final) out trace)
    (live : out.ms = none) : Cursor initial ⟨92, by decide⟩ out := by
  have ce := copy1_entry entry zeroFacts facts
  have regs := copy1_registers facts
  refine ⟨complete.2.trans (copy1_return initial ready final), live, ?_⟩
  change memoryImage initial.rip out.mem = Image.x86_64
  rw [← entry.ownImage]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  have member : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have pos := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (List.mem_range.mp hi)
  have slot := zero_slot_region entry zeroFacts
  have outside : ¬(Discv5.Copy.X86_64.destination (copy1Call initial ready final)).Contains
      (initial.rip + BitVec.ofNat 64 i) := by
    intro hit
    apply entry.portableSeparate (tableLoan initial) (by simp) (callerCode initial)
      (List.mem_append_right _ member) _ _ pos
    apply slot.2
    have dest := forward_slice (⟨ready.regs.r12,448⟩ : Region) slot.1 0 32 (by omega) (by change 0+32 ≤ 448; omega)
    apply dest.2
    simpa [Discv5.Copy.X86_64.destination, regs.1, regs.2.2.1] using hit
  rw [(X86_64.discv5_copy.equal.memorySafety (copyAuthority g) _ _ _ ce complete).2 _ outside]
  apply copy1_mem_frame entry facts
  · intro hit
    have ne : callerCode initial ≠ stack initial := by
      intro eq; have h := congrArg Region.size eq; change 449 = 192 at h; omega
    exact entry.stackSeparate _ (List.mem_append_right _ member) ne _ hit pos
  · intro hit
    exact entry.portableSeparate (tableLoan initial) (by simp) (callerCode initial)
      (List.mem_append_right _ member) _ hit pos
  · intro hit
    exact entry.portableSeparate (refreshLoan initial) (by simp) (callerCode initial)
      (List.mem_append_right _ member) _ hit pos

end Discv5.NodeAdd.X86_64
