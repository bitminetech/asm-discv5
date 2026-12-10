import Proofs.Discv5NodeAddX86_64CopySecond

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def copy3Arg1 (initial out : Cpu) := movePC out .rdi (out.regs.r12 + 72#64) (sitePC initial.rip ⟨97, by decide⟩)
def copy3Arg2 (initial out : Cpu) := movePC (copy3Arg1 initial out) .rsi (copy3Arg1 initial out).regs.rsp (sitePC initial.rip ⟨98, by decide⟩)
def copy3Arg3 (initial out : Cpu) := movePC (copy3Arg2 initial out) .rdx (Value.trunc .d 32) (sitePC initial.rip ⟨99, by decide⟩)
def copy3Call (initial out : Cpu) := ((copy3Arg3 initial out).push .q (sitePC initial.rip ⟨100, by decide⟩)).setRip (childPC initial.rip .copy)

theorem copy3_prepare {g : Grants} {initial out : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨96, by decide⟩ out) :
    ∃ events, Replay initial.rip (continuation initial) out events (copy3Arg3 initial out) ∧
      Cursor initial ⟨99, by decide⟩ (copy3Arg3 initial out) ∧ events.length = 3 := by
  obtain ⟨a, ac⟩ := cursor.leaAt (j := ⟨97, by decide⟩) entry .rdi .r12 72 5 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨97, by decide⟩ (copy3Arg1 initial out) at ac
  obtain ⟨b, bc⟩ := ac.moveAt (j := ⟨98, by decide⟩) entry .rsi .rsp 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨98, by decide⟩ (copy3Arg2 initial out) at bc
  obtain ⟨c, cc⟩ := bc.immAt (j := ⟨99, by decide⟩) entry .rdx 32 5 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨99, by decide⟩ (copy3Arg3 initial out) at cc
  exact ⟨_, (a.append b).append c, cc, by simp⟩

theorem copy3_target (base : Val) :
    sitePC base ⟨99, by decide⟩ + 5#64 + (-8934 : Val) = childPC base .copy := by
  simp [sitePC, offsets, childPC, childOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem native_copy3_call {g : Grants} {initial out : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨99, by decide⟩ (copy3Arg3 initial out)) :
    Replay initial.rip (continuation initial) (copy3Arg3 initial out)
      [observe (copy3Arg3 initial out) (instructionAt ⟨99, by decide⟩)] (copy3Call initial out) := by
  let i : Site := ⟨99, by decide⟩
  have member : childCode initial .copy ∈ codeRegions initial := by simp [codeRegions]
  have position : (childCode initial .copy).Contains (childPC initial.rip .copy) := by
    have pos := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (show 0 < childExtent .copy by decide +kernel)
    simpa [childCode] using pos
  have targetCanonical : canonical (childPC initial.rip .copy) = true := (entry.codeGrant _ member _ position).2
  have effect : step (instructionAt i) (copy3Arg3 initial out) = copy3Call initial out := by
    change step ⟨.call (.rel (-8934)), 5⟩ (copy3Arg3 initial out) = _
    have can : canonical ((copy3Arg3 initial out).rip + 5#64 + (-8934 : Val)) = true := by
      rw [cursor.pc, copy3_target]; exact targetCanonical
    rw [Discv5.Bucket.X86_64.call_effect _ _ cursor.live can, cursor.pc, copy3_target]
    have next : sitePC initial.rip ⟨99, by decide⟩ + 5#64 = sitePC initial.rip ⟨100, by decide⟩ := by
      apply site_add; decide +kernel
    rw [next]; rfl
  exact cursor.instruction entry effect rfl

theorem copy3_ready {g : Grants} {initial ready out result : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready out)
    {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (copy2Call initial out) result trace)
    (live : result.ms = none) : Copy2Ready initial ready result := by
  have ce := copy2_entry entry zeroFacts facts
  have regs := copy2_registers facts
  have abi := X86_64.discv5_copy.equal.abi (copyAuthority g) _ _ _ ce complete
  have r12 := congrArg (fun c : Cpu => c.regs.r12) abi.1
  have rbx := congrArg (fun c : Cpu => c.regs.rbx) abi.1
  have df := congrArg (fun c : Cpu => c.flags.df) abi.1
  have stack : result.regs.rsp = initial.regs.rsp - 88#64 := by rw [abi.2.1, regs.2.2.2.1]; bv_decide
  have slot : result.regs.r12 = ready.regs.r12 := by
    simpa [Discv5.Copy.X86_64.kept, copy2Call, copy2Arg3, copy2Arg2, copy2Arg1,
      movePC, Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView_q, facts.slot] using r12
  have source : result.regs.rbx = enrBase initial := by
    simpa [Discv5.Copy.X86_64.kept, copy2Call, copy2Arg3, copy2Arg2, copy2Arg1,
      movePC, Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView_q, facts.source] using rbx
  have direction : result.flags.df = false := by
    change result.flags.df = (copy2Call initial out).flags.df at df
    exact df.trans regs.2.2.2.2.2.1
  refine ⟨live, direction, stack, slot, source, ?_⟩
  intro p outsideStack outsideTable outsideTimer
  have slotRegion := zero_slot_region entry zeroFacts
  have dest := forward_slice (⟨ready.regs.r12,448⟩ : Region) slotRegion.1 32 33 (by omega) (by change 32+33 ≤ 448; omega)
  have away : ¬(Discv5.Copy.X86_64.destination (copy2Call initial out)).Contains p := by
    intro hit
    apply outsideTable
    apply slotRegion.2
    apply dest.2
    simpa [Discv5.Copy.X86_64.destination, regs.1, regs.2.2.1] using hit
  rw [(X86_64.discv5_copy.equal.memorySafety (copyAuthority g) _ _ _ ce complete).2 _ away]
  exact copy2_mem_frame entry facts outsideStack outsideTable outsideTimer

theorem copy3_registers {initial ready out : Cpu} (facts : Copy2Ready initial ready out) :
    (copy3Call initial out).regs.rdi = ready.regs.r12 + 72#64 ∧
    (copy3Call initial out).regs.rsi = initial.regs.rsp - 88#64 ∧
    (copy3Call initial out).regs.rdx = 32#64 ∧
    (copy3Call initial out).regs.rsp = initial.regs.rsp - 96#64 ∧
    (copy3Call initial out).rip = childPC initial.rip .copy ∧
    (copy3Call initial out).flags.df = false ∧ (copy3Call initial out).ms = none := by
  simp [copy3Call, copy3Arg3, copy3Arg2, copy3Arg1, movePC, Cpu.push, Cpu.setRip, Cpu.setReg,
    Regs.get, Regs.set, Value.writeView_q, Value.trunc, Size.mask, facts.slot, facts.source,
    facts.stackPointer, facts.direction, facts.live, BitVec.sub_sub]

theorem copy3_return (initial out : Cpu) :
    Discv5.Copy.X86_64.continuation (copy3Call initial out) = sitePC initial.rip ⟨100, by decide⟩ := by
  unfold Discv5.Copy.X86_64.continuation copy3Call
  change (((copy3Arg3 initial out).mem.writeSize .q ((copy3Arg3 initial out).regs.rsp - 8#64)
    (sitePC initial.rip ⟨100, by decide⟩)).readSize .q ((copy3Arg3 initial out).regs.rsp - 8#64)) = _
  exact Discv5.Bucket.X86_64.read_write_word _ _ _

theorem copy3_mem_frame {g : Grants} {initial ready out : Cpu} (entry : Entry g initial enr)
    (facts : Copy2Ready initial ready out) {p : Address} (outsideStack : ¬(stack initial).Contains p)
    (outsideTable : ¬(tableLoan initial).Contains p) (outsideTimer : ¬(refreshLoan initial).Contains p) :
    (copy3Call initial out).mem.read p = initial.mem.read p := by
  change (((copy3Arg3 initial out).mem.writeSize .q ((copy3Arg3 initial out).regs.rsp - 8#64) _).read p) = _
  have sp : (copy3Arg3 initial out).regs.rsp = initial.regs.rsp - 88#64 := by
    change out.regs.rsp = _; exact facts.stackPointer
  rw [sp, BitVec.sub_sub]
  change ((out.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [Discv5.Bucket.X86_64.writeN_outside]
  · exact facts.frame p outsideStack outsideTable outsideTimer
  · intro i hi eq
    apply outsideStack
    have h := Discv5.Bucket.X86_64.offset_in
      (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).1 hi
    exact (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).2 _ (by
      simpa [stackSlice] using eq ▸ h)

theorem copy3_image {g : Grants} {initial ready out : Cpu} (entry : Entry g initial enr)
    (facts : Copy2Ready initial ready out) :
    Discv5.Copy.X86_64.ImageLoaded (childPC initial.rip .copy) (copy3Call initial out).mem := by
  have original := entry.copyImage
  unfold Discv5.Copy.X86_64.ImageLoaded Discv5.Copy.X86_64.memoryImage at original ⊢
  rw [← original]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  apply copy3_mem_frame entry facts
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

theorem copy3_return_outside {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    ¬ (childCode initial .copy).Contains (sitePC initial.rip ⟨100, by decide⟩) := by
  intro hit
  have low := entry.codeBelow
  have caller : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have high : initial.rip.toNat + 449 ≤ 2^64 := entry.codeValid _ caller
  have ret : (sitePC initial.rip ⟨100, by decide⟩).toNat = initial.rip.toNat + 390 := by
    change (initial.rip + 390#64).toNat = _
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  have base : (childPC initial.rip .copy).toNat = initial.rip.toNat - 8544 := by
    change (initial.rip - 8544#64).toNat = _
    rw [BitVec.toNat_sub_of_le (by change 8544 ≤ initial.rip.toNat; omega)]
    rfl
  change (childPC initial.rip .copy).toNat ≤ (sitePC initial.rip ⟨100, by decide⟩).toNat ∧
    (sitePC initial.rip ⟨100, by decide⟩).toNat < (childPC initial.rip .copy).toNat + Discv5.Copy.Image.x86_64.length at hit
  rw [base, ret] at hit
  have size : Discv5.Copy.Image.x86_64.length = 9 := by decide +kernel
  omega

theorem copy3_entry {g : Grants} {initial ready out : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready out) :
    Discv5.Copy.X86_64.Entry (copyAuthority g) (copy3Call initial out) := by
  have regs := copy3_registers facts
  have slot := zero_slot_region entry zeroFacts
  have codeMember : childCode initial .copy ∈ codeRegions initial := by simp [codeRegions]
  have callerMember : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have stackMember : stack initial ∈ readRegions initial := by simp [readRegions]
  have enrMember : enrInput initial ∈ readRegions initial := by simp [readRegions]
  have tableMember : tableLoan initial ∈ writeRegions initial := by simp [writeRegions]
  have returnPart := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have sourcePart := stack_slice_nat entry (offset := 88) (width := 32) (by omega) (by omega)
  have destPart := forward_slice (⟨ready.regs.r12,448⟩ : Region) slot.1 72 32 (by omega) (by change 72 + 32 ≤ 448; omega)
  have retInside : (callerCode initial).Contains (sitePC initial.rip ⟨100, by decide⟩) := by
    have h := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ callerMember) (show 390 < 449 by decide)
    simpa [sitePC, offsets, callerCode] using h
  have retPermit := entry.codeGrant _ callerMember _ retInside
  have ce : Discv5.Copy.X86_64.code (copy3Call initial out) = childCode initial .copy := by
    simp [Discv5.Copy.X86_64.code, childCode, childExtent, regs]
  have se : Discv5.Copy.X86_64.source (copy3Call initial out) = ⟨initial.regs.rsp - 88#64,32⟩ := by
    simp [Discv5.Copy.X86_64.source, regs]
  have de : Discv5.Copy.X86_64.destination (copy3Call initial out) = ⟨ready.regs.r12 + 72#64,32⟩ := by
    simp [Discv5.Copy.X86_64.destination, regs]
  have re : Discv5.Copy.X86_64.stack (copy3Call initial out) = stackSlice initial 96 8 := by
    simp [Discv5.Copy.X86_64.stack, stackSlice, regs]
  have src : (⟨initial.regs.rsp - 88#64,32⟩ : Region).Valid ∧ ∀ p, (⟨initial.regs.rsp - 88#64,32⟩ : Region).Contains p → (stack initial).Contains p := by
    simpa [stackSlice] using sourcePart
  have dst : (⟨ready.regs.r12 + 72#64,32⟩ : Region).Valid ∧ ∀ p, (⟨ready.regs.r12 + 72#64,32⟩ : Region).Contains p → (tableLoan initial).Contains p := by
    refine ⟨?_, ?_⟩
    · simpa using destPart.1
    · intro p hp; exact slot.2 p (destPart.2 p (by simpa using hp))
  refine ⟨?_, regs.2.2.2.2.2.2, regs.2.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [regs.2.2.2.2.1]; exact copy3_image entry facts
  · rw [ce]; exact entry.codeValid _ codeMember
  · rw [se]; exact src.1
  · rw [de]; exact dst.1
  · rw [re]; exact returnPart.1
  · rw [se, de]; intro p sp dp
    exact entry.portableSeparate (tableLoan initial) (by simp) (stack initial)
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
  · rw [copy3_return]; exact retPermit.2
  · rw [ce, copy3_return]; exact copy3_return_outside entry
  · rw [copy3_return]; exact retPermit.1
  · rw [ce]; intro p hp; exact (entry.codeGrant _ codeMember p hp).1
  · rw [se]; intro p hp; exact (entry.readGrant _ stackMember p (src.2 p hp)).1
  · rw [re]; intro p hp; exact (entry.readGrant _ stackMember p (returnPart.2 p hp)).1
  · rw [de]; intro p hp; exact (entry.writeGrant _ tableMember p (dst.2 p hp)).1

theorem copy3_completed {g : Grants} {initial ready out : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready out) :
    ∃ (result : Cpu) (trace : List Discv5.Copy.X86_64.Observation) (events : List Access),
      Discv5.Copy.X86_64.Completed (copy3Call initial out) result trace ∧
      Replay initial.rip (continuation initial) (copy3Call initial out) events result ∧
      events.length = 36 ∧ result.rip = sitePC initial.rip ⟨100, by decide⟩ ∧ result.ms = none ∧
      result.regs.rsp = initial.regs.rsp - 88#64 ∧
      Discv5.Copy.X86_64.readBytes result.mem (ready.regs.r12 + 72#64) 32 =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes (copy3Call initial out).mem (initial.regs.rsp - 88#64) 32) := by
  have ce := copy3_entry entry zeroFacts facts
  have regs := copy3_registers facts
  obtain ⟨result, trace, complete, live, count⟩ := (X86_64.discv5_copy.equal.termination (copyAuthority g) _ ce).1
  have abi := X86_64.discv5_copy.equal.abi (copyAuthority g) _ _ _ ce complete
  have reference := X86_64.discv5_copy.equal.reference (copyAuthority g) _ _ _ ce complete
  have run := complete.1
  rw [regs.2.2.2.2.1] at run
  obtain ⟨events, lifted, length⟩ := inline_copy entry run
  have size : events.length = 36 := by rw [length, count, regs.2.2.1]; decide +kernel
  have sp : result.regs.rsp = initial.regs.rsp - 88#64 := by rw [abi.2.1, regs.2.2.2.1]; bv_decide
  refine ⟨result, trace, events, complete, lifted, size, abi.2.2.trans (copy3_return initial out), live, sp, ?_⟩
  simpa [regs.1, regs.2.1, regs.2.2.1] using reference.1

theorem copy3_return_cursor {g : Grants} {initial ready out result : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready out)
    {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (copy3Call initial out) result trace)
    (live : result.ms = none) : Cursor initial ⟨100, by decide⟩ result := by
  have ce := copy3_entry entry zeroFacts facts
  have regs := copy3_registers facts
  refine ⟨complete.2.trans (copy3_return initial out), live, ?_⟩
  change memoryImage initial.rip result.mem = Image.x86_64
  rw [← entry.ownImage]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  have member : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have pos := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (List.mem_range.mp hi)
  have slot := zero_slot_region entry zeroFacts
  have outside : ¬(Discv5.Copy.X86_64.destination (copy3Call initial out)).Contains
      (initial.rip + BitVec.ofNat 64 i) := by
    intro hit
    apply entry.portableSeparate (tableLoan initial) (by simp) (callerCode initial)
      (List.mem_append_right _ member) _ _ pos
    apply slot.2
    have dest := forward_slice (⟨ready.regs.r12,448⟩ : Region) slot.1 72 32 (by omega) (by change 72+32 ≤ 448; omega)
    apply dest.2
    simpa [Discv5.Copy.X86_64.destination, regs.1, regs.2.2.1] using hit
  rw [(X86_64.discv5_copy.equal.memorySafety (copyAuthority g) _ _ _ ce complete).2 _ outside]
  apply copy3_mem_frame entry facts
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
