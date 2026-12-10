import Proofs.Discv5NodeAddX86_64CopyOriginal

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

theorem copy2_destination_frame {g : Grants} {initial ready out result : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready out)
    {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (copy2Call initial out) result trace)
    {p : Address} (away : ¬(Discv5.Copy.X86_64.destination (copy2Call initial out)).Contains p)
    (outsidePush : ¬(stackSlice initial 96 8).Contains p) : result.mem.read p = out.mem.read p := by
  have ce := copy2_entry entry zeroFacts facts
  rw [(X86_64.discv5_copy.equal.memorySafety (copyAuthority g) _ _ _ ce complete).2 _ away]
  change (((copy2Arg3 initial out).mem.writeSize .q ((copy2Arg3 initial out).regs.rsp - 8#64) _).read p) = _
  have sp : (copy2Arg3 initial out).regs.rsp = initial.regs.rsp - 88#64 := by
    change out.regs.rsp = _; exact facts.stackPointer
  rw [sp, BitVec.sub_sub]
  change ((out.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [Discv5.Bucket.X86_64.writeN_outside]
  intro i hi eq
  apply outsidePush
  have pos := Discv5.Bucket.X86_64.offset_in
    (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).1 hi
  simpa [stackSlice] using eq ▸ pos

theorem copy2_byte_frame {g : Grants} {initial ready out result : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready out)
    {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (copy2Call initial out) result trace)
    {p : Address} (outsideTable : ¬(tableLoan initial).Contains p)
    (outsidePush : ¬(stackSlice initial 96 8).Contains p) : result.mem.read p = out.mem.read p := by
  have regs := copy2_registers facts
  have slot := zero_slot_region entry zeroFacts
  have dest := forward_slice (⟨ready.regs.r12,448⟩ : Region) slot.1 32 33 (by omega) (by change 32+33 ≤ 448; omega)
  have away : ¬(Discv5.Copy.X86_64.destination (copy2Call initial out)).Contains p := by
    intro hit; apply outsideTable; apply slot.2; apply dest.2
    simpa [Discv5.Copy.X86_64.destination, regs.1, regs.2.2.1] using hit
  exact copy2_destination_frame entry zeroFacts facts complete away outsidePush

theorem copy3_destination_frame {g : Grants} {initial ready out result : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready out)
    {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (copy3Call initial out) result trace)
    {p : Address} (away : ¬(Discv5.Copy.X86_64.destination (copy3Call initial out)).Contains p)
    (outsidePush : ¬(stackSlice initial 96 8).Contains p) : result.mem.read p = out.mem.read p := by
  have ce := copy3_entry entry zeroFacts facts
  rw [(X86_64.discv5_copy.equal.memorySafety (copyAuthority g) _ _ _ ce complete).2 _ away]
  change (((copy3Arg3 initial out).mem.writeSize .q ((copy3Arg3 initial out).regs.rsp - 8#64) _).read p) = _
  have sp : (copy3Arg3 initial out).regs.rsp = initial.regs.rsp - 88#64 := by
    change out.regs.rsp = _; exact facts.stackPointer
  rw [sp, BitVec.sub_sub]
  change ((out.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [Discv5.Bucket.X86_64.writeN_outside]
  intro i hi eq
  apply outsidePush
  have pos := Discv5.Bucket.X86_64.offset_in
    (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).1 hi
  simpa [stackSlice] using eq ▸ pos

theorem copy3_byte_frame {g : Grants} {initial ready out result : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready out)
    {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (copy3Call initial out) result trace)
    {p : Address} (outsideTable : ¬(tableLoan initial).Contains p)
    (outsidePush : ¬(stackSlice initial 96 8).Contains p) : result.mem.read p = out.mem.read p := by
  have regs := copy3_registers facts
  have slot := zero_slot_region entry zeroFacts
  have dest := forward_slice (⟨ready.regs.r12,448⟩ : Region) slot.1 72 32 (by omega) (by change 72+32 ≤ 448; omega)
  have away : ¬(Discv5.Copy.X86_64.destination (copy3Call initial out)).Contains p := by
    intro hit; apply outsideTable; apply slot.2; apply dest.2
    simpa [Discv5.Copy.X86_64.destination, regs.1, regs.2.2.1] using hit
  exact copy3_destination_frame entry zeroFacts facts complete away outsidePush

theorem copy1_destination_frame {g : Grants} {initial ready final result : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy1Ready initial ready final)
    {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (copy1Call initial ready final) result trace)
    {p : Address} (away : ¬(Discv5.Copy.X86_64.destination (copy1Call initial ready final)).Contains p)
    (outsidePush : ¬(stackSlice initial 96 8).Contains p) : result.mem.read p = (timerReady initial ready final).mem.read p := by
  have ce := copy1_entry entry zeroFacts facts
  rw [(X86_64.discv5_copy.equal.memorySafety (copyAuthority g) _ _ _ ce complete).2 _ away]
  change (((copy1Arg3 initial ready final).mem.writeSize .q ((copy1Arg3 initial ready final).regs.rsp - 8#64) _).read p) = _
  have sp : (copy1Arg3 initial ready final).regs.rsp = initial.regs.rsp - 88#64 := by
    change (timerReady initial ready final).regs.rsp = _; exact facts.stackPointer
  rw [sp, BitVec.sub_sub]
  change (((timerReady initial ready final).mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [Discv5.Bucket.X86_64.writeN_outside]
  intro i hi eq
  apply outsidePush
  have pos := Discv5.Bucket.X86_64.offset_in
    (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).1 hi
  simpa [stackSlice] using eq ▸ pos

theorem copy1_byte_frame {g : Grants} {initial ready final result : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy1Ready initial ready final)
    {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (copy1Call initial ready final) result trace)
    {p : Address} (outsideTable : ¬(tableLoan initial).Contains p)
    (outsidePush : ¬(stackSlice initial 96 8).Contains p) : result.mem.read p = (timerReady initial ready final).mem.read p := by
  have regs := copy1_registers facts
  have slot := zero_slot_region entry zeroFacts
  have dest := forward_slice (⟨ready.regs.r12,448⟩ : Region) slot.1 0 32 (by omega) (by change 0+32 ≤ 448; omega)
  have away : ¬(Discv5.Copy.X86_64.destination (copy1Call initial ready final)).Contains p := by
    intro hit; apply outsideTable; apply slot.2; apply dest.2
    simpa [Discv5.Copy.X86_64.destination, regs.1, regs.2.2.1] using hit
  exact copy1_destination_frame entry zeroFacts facts complete away outsidePush

theorem timer_before_frame {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {p : Address}
    (outsideTable : ¬(tableLoan initial).Contains p) (outsideTimer : ¬(refreshLoan initial).Contains p) :
    (timerReady initial ready final).mem.read p = final.mem.read p := by
  have fresh : (slotFreshWrite initial ready final).mem.read p = final.mem.read p := by
    change (((((final.mem.writeN (ready.regs.r12 + 104#64) _ 1).writeN (ready.regs.r12 + 105#64) _ 1).writeN
      (ready.regs.r12 + 120#64) _ 8).writeN (ready.regs.r12 + 128#64) _ 8).read p) = _
    rw [slot_store_frame entry facts p outsideTable (off:=128) (width:=8) (by decide),
      slot_store_frame entry facts p outsideTable (off:=120) (width:=8) (by decide),
      slot_store_frame entry facts p outsideTable (off:=105) (width:=1) (by decide),
      slot_store_frame entry facts p outsideTable (off:=104) (width:=1) (by decide)]
  by_cases zero : currentTimer initial ready final = 0#64
  · simp only [timerReady, zero, if_pos]
    change (((slotFreshWrite initial ready final).mem.writeN (stateBase initial+168#64) _ 8).read p) = _
    rw [Discv5.Bucket.X86_64.writeN_outside]
    · exact fresh
    · intro i hi eq
      apply outsideTimer
      have region : refreshLoan initial ∈ writeRegions initial := by simp [writeRegions]
      exact eq ▸ Discv5.Bucket.X86_64.offset_in (entry.writeValid _ region) hi
  · simp only [timerReady, zero, if_false]
    exact fresh

theorem zero_byte_frame {g : Grants} {initial ready result : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) result trace)
    {p : Address} (outsideTable : ¬(tableLoan initial).Contains p)
    (outsidePush : ¬(stackSlice initial 96 8).Contains p) : result.mem.read p = ready.mem.read p := by
  have ce := zero_entry entry facts
  have regs := zero_call_registers facts
  have slot := zero_slot_region entry facts
  have away : ¬(Discv5.Zero.X86_64.outputExtent (zeroCallState initial ready)).Contains p := by
    intro hit; apply outsideTable; apply slot.2
    simpa [Discv5.Zero.X86_64.outputExtent, regs.1, regs.2.1] using hit
  rw [(X86_64.discv5_zero.equal.memorySafety (zeroAuthority g) _ _ _ ce complete).2 _ away]
  change (((zeroArg2 initial ready).mem.writeSize .q ((zeroArg2 initial ready).regs.rsp - 8#64) _).read p) = _
  have sp : (zeroArg2 initial ready).regs.rsp = initial.regs.rsp - 88#64 := by
    change ready.regs.rsp = _; exact facts.stackPointer
  rw [sp, BitVec.sub_sub]
  change ((ready.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [Discv5.Bucket.X86_64.writeN_outside]
  intro i hi eq
  apply outsidePush
  have pos := Discv5.Bucket.X86_64.offset_in
    (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).1 hi
  simpa [stackSlice] using eq ▸ pos

theorem slot_store_slot_frame {g : Grants} {initial ready : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) (p : Address) (outside : ¬(⟨ready.regs.r12,448⟩ : Region).Contains p)
    {off width : Nat} (bound : off+width ≤ 448) (memory : Mem) (value : Val) :
    (memory.writeN (ready.regs.r12 + BitVec.ofNat 64 off) value width).read p = memory.read p := by
  apply Discv5.Bucket.X86_64.writeN_outside
  intro i hi eq
  apply outside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  exact eq ▸ Discv5.Bucket.X86_64.offset_in (zero_slot_region entry facts).1 (by omega : off+i < 448)

theorem field_slot_frame {g : Grants} {initial ready s : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {p : Address} (outside : ¬(⟨ready.regs.r12,448⟩ : Region).Contains p) :
    (copy4Arg initial ready s).mem.read p = s.mem.read p := by
  have region := zero_slot_region entry facts
  have away (off : Nat) (bound : off + 8 ≤ 448) :
      ∀ z < 8, p ≠ (ready.regs.r12 + BitVec.ofNat 64 off) + BitVec.ofNat 64 z := by
    intro z hz eq
    apply outside
    have pos := Discv5.Bucket.X86_64.offset_in region.1 (show off + z < 448 by omega)
    rw [eq]
    simpa [BitVec.ofNat_add, BitVec.add_assoc] using pos
  change (((fieldLoad2 initial ready s).mem.writeN (ready.regs.r12+136#64) _ 8).read p) = _
  rw [Discv5.Bucket.X86_64.writeN_outside]
  · change (((fieldLoad1 initial s).mem.writeN (ready.regs.r12+112#64) _ 8).read p) = _
    rw [Discv5.Bucket.X86_64.writeN_outside]
    · rfl
    · exact away 112 (by omega)
  · exact away 136 (by omega)

theorem copy4_destination_frame {g : Grants} {initial ready s result : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready s) (record : s.regs.rbp = recordBase initial)
    {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (copy4Call initial ready s) result trace)
    {p : Address} (away : ¬(Discv5.Copy.X86_64.destination (copy4Call initial ready s)).Contains p)
    (outsidePush : ¬(stackSlice initial 96 8).Contains p) : result.mem.read p = (copy4Arg initial ready s).mem.read p := by
  have ce := copy4_entry entry zeroFacts facts record
  rw [(X86_64.discv5_copy.equal.memorySafety (copyAuthority g) _ _ _ ce complete).2 _ away]
  change (((copy4Arg initial ready s).mem.writeSize .q ((copy4Arg initial ready s).regs.rsp - 8#64) _).read p) = _
  have sp : (copy4Arg initial ready s).regs.rsp = initial.regs.rsp - 88#64 := by
    simp [copy4Arg, copy4Offset, addRegisters, fieldLoad3, fieldStore2, fieldLoad2, fieldStore1, fieldLoad1, wordStore, movePC, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView_q, facts.stackPointer]
  rw [sp, BitVec.sub_sub]
  change (((copy4Arg initial ready s).mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [Discv5.Bucket.X86_64.writeN_outside]
  intro i hi eq
  apply outsidePush
  have pos := Discv5.Bucket.X86_64.offset_in
    (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).1 hi
  simpa [stackSlice] using eq ▸ pos

theorem copy4_byte_frame {g : Grants} {initial ready s result : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready s) (record : s.regs.rbp = recordBase initial)
    {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (copy4Call initial ready s) result trace)
    {p : Address} (outsideTable : ¬(tableLoan initial).Contains p)
    (outsidePush : ¬(stackSlice initial 96 8).Contains p) : result.mem.read p = s.mem.read p := by
  have regs := copy4_registers entry zeroFacts facts record
  have slot := zero_slot_region entry zeroFacts
  have dest := forward_slice (⟨ready.regs.r12,448⟩ : Region) slot.1 144 (recordLength initial) entry.recordBound.1 (by change 144 + recordLength initial ≤ 448; have h := entry.recordBound; omega)
  have away : ¬(Discv5.Copy.X86_64.destination (copy4Call initial ready s)).Contains p := by
    intro hit; apply outsideTable; apply slot.2; apply dest.2
    simpa [Discv5.Copy.X86_64.destination, regs.1, regs.2.2.1, recordLength] using hit
  rw [copy4_destination_frame entry zeroFacts facts record complete away outsidePush]
  exact field_frame entry zeroFacts outsideTable

theorem copy2_slot_frame {g : Grants} {initial ready out result : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready out)
    {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (copy2Call initial out) result trace)
    {p : Address} (outsideTable : ¬(⟨ready.regs.r12,448⟩ : Region).Contains p)
    (outsidePush : ¬(stackSlice initial 96 8).Contains p) : result.mem.read p = out.mem.read p := by
  have ce := copy2_entry entry zeroFacts facts
  have regs := copy2_registers facts
  have slot := zero_slot_region entry zeroFacts
  have dest := forward_slice (⟨ready.regs.r12,448⟩ : Region) slot.1 32 33 (by omega) (by change 32+33 ≤ 448; omega)
  have away : ¬(Discv5.Copy.X86_64.destination (copy2Call initial out)).Contains p := by
    intro hit; apply outsideTable; apply dest.2
    simpa [Discv5.Copy.X86_64.destination, regs.1, regs.2.2.1] using hit
  rw [(X86_64.discv5_copy.equal.memorySafety (copyAuthority g) _ _ _ ce complete).2 _ away]
  change (((copy2Arg3 initial out).mem.writeSize .q ((copy2Arg3 initial out).regs.rsp - 8#64) _).read p) = _
  have sp : (copy2Arg3 initial out).regs.rsp = initial.regs.rsp - 88#64 := by
    change out.regs.rsp = _; exact facts.stackPointer
  rw [sp, BitVec.sub_sub]
  change ((out.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [Discv5.Bucket.X86_64.writeN_outside]
  intro i hi eq
  apply outsidePush
  have pos := Discv5.Bucket.X86_64.offset_in
    (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).1 hi
  simpa [stackSlice] using eq ▸ pos

theorem copy3_slot_frame {g : Grants} {initial ready out result : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready out)
    {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (copy3Call initial out) result trace)
    {p : Address} (outsideTable : ¬(⟨ready.regs.r12,448⟩ : Region).Contains p)
    (outsidePush : ¬(stackSlice initial 96 8).Contains p) : result.mem.read p = out.mem.read p := by
  have ce := copy3_entry entry zeroFacts facts
  have regs := copy3_registers facts
  have slot := zero_slot_region entry zeroFacts
  have dest := forward_slice (⟨ready.regs.r12,448⟩ : Region) slot.1 72 32 (by omega) (by change 72+32 ≤ 448; omega)
  have away : ¬(Discv5.Copy.X86_64.destination (copy3Call initial out)).Contains p := by
    intro hit; apply outsideTable; apply dest.2
    simpa [Discv5.Copy.X86_64.destination, regs.1, regs.2.2.1] using hit
  rw [(X86_64.discv5_copy.equal.memorySafety (copyAuthority g) _ _ _ ce complete).2 _ away]
  change (((copy3Arg3 initial out).mem.writeSize .q ((copy3Arg3 initial out).regs.rsp - 8#64) _).read p) = _
  have sp : (copy3Arg3 initial out).regs.rsp = initial.regs.rsp - 88#64 := by
    change out.regs.rsp = _; exact facts.stackPointer
  rw [sp, BitVec.sub_sub]
  change ((out.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [Discv5.Bucket.X86_64.writeN_outside]
  intro i hi eq
  apply outsidePush
  have pos := Discv5.Bucket.X86_64.offset_in
    (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).1 hi
  simpa [stackSlice] using eq ▸ pos

theorem copy4_slot_frame {g : Grants} {initial ready s result : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready s) (record : s.regs.rbp = recordBase initial)
    {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (copy4Call initial ready s) result trace)
    {p : Address} (outsideTable : ¬(⟨ready.regs.r12,448⟩ : Region).Contains p)
    (outsidePush : ¬(stackSlice initial 96 8).Contains p) : result.mem.read p = s.mem.read p := by
  have ce := copy4_entry entry zeroFacts facts record
  have regs := copy4_registers entry zeroFacts facts record
  have slot := zero_slot_region entry zeroFacts
  have dest := forward_slice (⟨ready.regs.r12,448⟩ : Region) slot.1 144 (recordLength initial) entry.recordBound.1 (by change 144 + recordLength initial ≤ 448; have h := entry.recordBound; omega)
  have away : ¬(Discv5.Copy.X86_64.destination (copy4Call initial ready s)).Contains p := by
    intro hit; apply outsideTable; apply dest.2
    simpa [Discv5.Copy.X86_64.destination, regs.1, regs.2.2.1, recordLength] using hit
  rw [(X86_64.discv5_copy.equal.memorySafety (copyAuthority g) _ _ _ ce complete).2 _ away]
  change (((copy4Arg initial ready s).mem.writeSize .q ((copy4Arg initial ready s).regs.rsp - 8#64) _).read p) = _
  have sp : (copy4Arg initial ready s).regs.rsp = initial.regs.rsp - 88#64 := by
    simp [copy4Arg, copy4Offset, addRegisters, fieldLoad3, fieldStore2, fieldLoad2, fieldStore1, fieldLoad1, wordStore, movePC, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView_q, facts.stackPointer]
  rw [sp, BitVec.sub_sub]
  change (((copy4Arg initial ready s).mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [Discv5.Bucket.X86_64.writeN_outside]
  · exact field_slot_frame entry zeroFacts outsideTable
  · intro i hi eq
    apply outsidePush
    have pos := Discv5.Bucket.X86_64.offset_in
      (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).1 hi
    simpa [stackSlice] using eq ▸ pos

theorem copy1_slot_frame {g : Grants} {initial ready final result : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy1Ready initial ready final)
    {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (copy1Call initial ready final) result trace)
    {p : Address} (outsideTable : ¬(⟨ready.regs.r12,448⟩ : Region).Contains p)
    (outsidePush : ¬(stackSlice initial 96 8).Contains p) : result.mem.read p = (timerReady initial ready final).mem.read p := by
  have ce := copy1_entry entry zeroFacts facts
  have regs := copy1_registers facts
  have slot := zero_slot_region entry zeroFacts
  have dest := forward_slice (⟨ready.regs.r12,448⟩ : Region) slot.1 0 32 (by omega) (by change 0+32 ≤ 448; omega)
  have away : ¬(Discv5.Copy.X86_64.destination (copy1Call initial ready final)).Contains p := by
    intro hit; apply outsideTable; apply dest.2
    simpa [Discv5.Copy.X86_64.destination, regs.1, regs.2.2.1] using hit
  rw [(X86_64.discv5_copy.equal.memorySafety (copyAuthority g) _ _ _ ce complete).2 _ away]
  change (((copy1Arg3 initial ready final).mem.writeSize .q ((copy1Arg3 initial ready final).regs.rsp - 8#64) _).read p) = _
  have sp : (copy1Arg3 initial ready final).regs.rsp = initial.regs.rsp - 88#64 := by
    change (timerReady initial ready final).regs.rsp = _; exact facts.stackPointer
  rw [sp, BitVec.sub_sub]
  change (((timerReady initial ready final).mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [Discv5.Bucket.X86_64.writeN_outside]
  intro i hi eq
  apply outsidePush
  have pos := Discv5.Bucket.X86_64.offset_in
    (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).1 hi
  simpa [stackSlice] using eq ▸ pos

theorem timer_before_slot_frame {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {p : Address}
    (outsideTable : ¬(⟨ready.regs.r12,448⟩ : Region).Contains p) (outsideTimer : ¬(refreshLoan initial).Contains p) :
    (timerReady initial ready final).mem.read p = final.mem.read p := by
  have fresh : (slotFreshWrite initial ready final).mem.read p = final.mem.read p := by
    change (((((final.mem.writeN (ready.regs.r12 + 104#64) _ 1).writeN (ready.regs.r12 + 105#64) _ 1).writeN
      (ready.regs.r12 + 120#64) _ 8).writeN (ready.regs.r12 + 128#64) _ 8).read p) = _
    rw [slot_store_slot_frame entry facts p outsideTable (off:=128) (width:=8) (by decide),
      slot_store_slot_frame entry facts p outsideTable (off:=120) (width:=8) (by decide),
      slot_store_slot_frame entry facts p outsideTable (off:=105) (width:=1) (by decide),
      slot_store_slot_frame entry facts p outsideTable (off:=104) (width:=1) (by decide)]
  by_cases zero : currentTimer initial ready final = 0#64
  · simp only [timerReady, zero, if_pos]
    change (((slotFreshWrite initial ready final).mem.writeN (stateBase initial+168#64) _ 8).read p) = _
    rw [Discv5.Bucket.X86_64.writeN_outside]
    · exact fresh
    · intro i hi eq
      apply outsideTimer
      have region : refreshLoan initial ∈ writeRegions initial := by simp [writeRegions]
      exact eq ▸ Discv5.Bucket.X86_64.offset_in (entry.writeValid _ region) hi
  · simp only [timerReady, zero, if_false]
    exact fresh

theorem zero_slot_frame {g : Grants} {initial ready result : Cpu} (entry : Entry g initial enr)
    (facts : ZeroReady initial ready) {trace : List Discv5.Zero.X86_64.Observation}
    (complete : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) result trace)
    {p : Address} (outsideTable : ¬(⟨ready.regs.r12,448⟩ : Region).Contains p)
    (outsidePush : ¬(stackSlice initial 96 8).Contains p) : result.mem.read p = ready.mem.read p := by
  have ce := zero_entry entry facts
  have regs := zero_call_registers facts
  have slot := zero_slot_region entry facts
  have away : ¬(Discv5.Zero.X86_64.outputExtent (zeroCallState initial ready)).Contains p := by
    intro hit; apply outsideTable
    simpa [Discv5.Zero.X86_64.outputExtent, regs.1, regs.2.1] using hit
  rw [(X86_64.discv5_zero.equal.memorySafety (zeroAuthority g) _ _ _ ce complete).2 _ away]
  change (((zeroArg2 initial ready).mem.writeSize .q ((zeroArg2 initial ready).regs.rsp - 8#64) _).read p) = _
  have sp : (zeroArg2 initial ready).regs.rsp = initial.regs.rsp - 88#64 := by
    change ready.regs.rsp = _; exact facts.stackPointer
  rw [sp, BitVec.sub_sub]
  change ((ready.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [Discv5.Bucket.X86_64.writeN_outside]
  intro i hi eq
  apply outsidePush
  have pos := Discv5.Bucket.X86_64.offset_in
    (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).1 hi
  simpa [stackSlice] using eq ▸ pos

theorem install_byte_frame {g : Grants} {initial ready zero one two three four : Cpu}
    (entry : Entry g initial enr) (zeroFacts : ZeroReady initial ready)
    (facts1 : Copy1Ready initial ready zero) (facts2 : Copy2Ready initial ready one)
    (facts3 : Copy2Ready initial ready two) (facts4 : Copy2Ready initial ready three)
    (record : three.regs.rbp = recordBase initial)
    {zt : List Discv5.Zero.X86_64.Observation}
    {t1 t2 t3 t4 : List Discv5.Copy.X86_64.Observation}
    (z : Discv5.Zero.X86_64.Completed (zeroCallState initial ready) zero zt)
    (c1 : Discv5.Copy.X86_64.Completed (copy1Call initial ready zero) one t1)
    (c2 : Discv5.Copy.X86_64.Completed (copy2Call initial one) two t2)
    (c3 : Discv5.Copy.X86_64.Completed (copy3Call initial two) three t3)
    (c4 : Discv5.Copy.X86_64.Completed (copy4Call initial ready three) four t4)
    {p : Address} (outsideTable : ¬(tableLoan initial).Contains p)
    (outsideTimer : ¬(refreshLoan initial).Contains p)
    (outsidePush : ¬(stackSlice initial 96 8).Contains p) : four.mem.read p = ready.mem.read p := by
  rw [copy4_byte_frame entry zeroFacts facts4 record c4 outsideTable outsidePush,
    copy3_byte_frame entry zeroFacts facts3 c3 outsideTable outsidePush,
    copy2_byte_frame entry zeroFacts facts2 c2 outsideTable outsidePush,
    copy1_byte_frame entry zeroFacts facts1 c1 outsideTable outsidePush,
    timer_before_frame entry zeroFacts outsideTable outsideTimer,
    zero_byte_frame entry zeroFacts z outsideTable outsidePush]

end Discv5.NodeAdd.X86_64
