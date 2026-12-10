import Proofs.Discv5NodeAddX86_64RefreshReference
import Proofs.Discv5NodeAddX86_64SlotBytes

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def refreshCopy1Arg1 (initial ready final : Cpu) :=
  movePC ready .rdi ready.regs.r12 (sitePC initial.rip ⟨89, by decide⟩)
def refreshCopy1Arg2 (initial ready final : Cpu) :=
  movePC (refreshCopy1Arg1 initial ready final) .rsi (refreshCopy1Arg1 initial ready final).regs.rbx (sitePC initial.rip ⟨90, by decide⟩)
def refreshCopy1Arg3 (initial ready final : Cpu) :=
  movePC (refreshCopy1Arg2 initial ready final) .rdx (Value.trunc .d 32) (sitePC initial.rip ⟨91, by decide⟩)
def refreshCopy1Call (initial ready final : Cpu) :=
  ((refreshCopy1Arg3 initial ready final).push .q (sitePC initial.rip ⟨92, by decide⟩)).setRip (childPC initial.rip .copy)

structure RefreshCopy1Ready (initial ready final : Cpu) : Prop where
  live : ready.ms = none
  direction : ready.flags.df = false
  stackPointer : ready.regs.rsp = initial.regs.rsp - 88#64
  slot : ready.regs.r12 = ready.regs.r12
  source : ready.regs.rbx = enrBase initial
  frame : ∀ p, ¬(stack initial).Contains p → ¬(tableLoan initial).Contains p →
    ¬(refreshLoan initial).Contains p → ready.mem.read p = initial.mem.read p

theorem refresh_copy1_registers {initial ready final : Cpu} (facts : RefreshCopy1Ready initial ready final) :
    (refreshCopy1Call initial ready final).regs.rdi = ready.regs.r12 ∧
    (refreshCopy1Call initial ready final).regs.rsi = enrBase initial ∧
    (refreshCopy1Call initial ready final).regs.rdx = 32#64 ∧
    (refreshCopy1Call initial ready final).regs.rsp = initial.regs.rsp - 96#64 ∧
    (refreshCopy1Call initial ready final).rip = childPC initial.rip .copy ∧
    (refreshCopy1Call initial ready final).flags.df = false ∧ (refreshCopy1Call initial ready final).ms = none := by
  simp [refreshCopy1Call, refreshCopy1Arg3, refreshCopy1Arg2, refreshCopy1Arg1, movePC, Cpu.push, Cpu.setRip, Cpu.setReg,
    Regs.get, Regs.set, Value.writeView_q, Value.trunc, Size.mask, facts.slot, facts.source,
    facts.stackPointer, facts.direction, facts.live, BitVec.sub_sub]

theorem refresh_copy1_return (initial ready final : Cpu) :
    Discv5.Copy.X86_64.continuation (refreshCopy1Call initial ready final) = sitePC initial.rip ⟨92, by decide⟩ := by
  unfold Discv5.Copy.X86_64.continuation refreshCopy1Call
  change (((refreshCopy1Arg3 initial ready final).mem.writeSize .q ((refreshCopy1Arg3 initial ready final).regs.rsp - 8#64)
    (sitePC initial.rip ⟨92, by decide⟩)).readSize .q ((refreshCopy1Arg3 initial ready final).regs.rsp - 8#64)) = _
  exact Discv5.Bucket.X86_64.read_write_word _ _ _

theorem refresh_copy1_mem_frame {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : RefreshCopy1Ready initial ready final) {p : Address} (outsideStack : ¬(stack initial).Contains p)
    (outsideTable : ¬(tableLoan initial).Contains p) (outsideTimer : ¬(refreshLoan initial).Contains p) :
    (refreshCopy1Call initial ready final).mem.read p = initial.mem.read p := by
  change (((refreshCopy1Arg3 initial ready final).mem.writeSize .q ((refreshCopy1Arg3 initial ready final).regs.rsp - 8#64) _).read p) = _
  have sp : (refreshCopy1Arg3 initial ready final).regs.rsp = initial.regs.rsp - 88#64 := by
    change ready.regs.rsp = _; exact facts.stackPointer
  rw [sp, BitVec.sub_sub]
  change ((ready.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [Discv5.Bucket.X86_64.writeN_outside]
  · exact facts.frame p outsideStack outsideTable outsideTimer
  · intro i hi eq
    apply outsideStack
    have h := Discv5.Bucket.X86_64.offset_in
      (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).1 hi
    exact (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).2 _ (by
      simpa [stackSlice] using eq ▸ h)

theorem refresh_copy1_image {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (facts : RefreshCopy1Ready initial ready final) :
    Discv5.Copy.X86_64.ImageLoaded (childPC initial.rip .copy) (refreshCopy1Call initial ready final).mem := by
  have original := entry.copyImage
  unfold Discv5.Copy.X86_64.ImageLoaded Discv5.Copy.X86_64.memoryImage at original ⊢
  rw [← original]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  apply refresh_copy1_mem_frame entry facts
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

theorem refresh_copy1_entry {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : RefreshCopy1Ready initial ready final) :
    Discv5.Copy.X86_64.Entry (copyAuthority g) (refreshCopy1Call initial ready final) := by
  have regs := refresh_copy1_registers facts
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
  have ce : Discv5.Copy.X86_64.code (refreshCopy1Call initial ready final) = childCode initial .copy := by
    simp [Discv5.Copy.X86_64.code, childCode, childExtent, regs]
  have se : Discv5.Copy.X86_64.source (refreshCopy1Call initial ready final) = ⟨enrBase initial,32⟩ := by
    simp [Discv5.Copy.X86_64.source, regs]
  have de : Discv5.Copy.X86_64.destination (refreshCopy1Call initial ready final) = ⟨ready.regs.r12,32⟩ := by
    simp [Discv5.Copy.X86_64.destination, regs]
  have re : Discv5.Copy.X86_64.stack (refreshCopy1Call initial ready final) = stackSlice initial 96 8 := by
    simp [Discv5.Copy.X86_64.stack, stackSlice, regs]
  have src : (⟨enrBase initial,32⟩ : Region).Valid ∧ ∀ p, (⟨enrBase initial,32⟩ : Region).Contains p → (enrInput initial).Contains p := by
    simpa [enrInput] using sourcePart
  have dst : (⟨ready.regs.r12,32⟩ : Region).Valid ∧ ∀ p, (⟨ready.regs.r12,32⟩ : Region).Contains p → (tableLoan initial).Contains p := by
    refine ⟨?_, ?_⟩
    · simpa using destPart.1
    · intro p hp; exact slot.2 p (destPart.2 p (by simpa using hp))
  refine ⟨?_, regs.2.2.2.2.2.2, regs.2.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [regs.2.2.2.2.1]; exact refresh_copy1_image entry facts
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
  · rw [refresh_copy1_return]; exact retPermit.2
  · rw [ce, refresh_copy1_return]; exact copy1_return_outside entry
  · rw [refresh_copy1_return]; exact retPermit.1
  · rw [ce]; intro p hp; exact (entry.codeGrant _ codeMember p hp).1
  · rw [se]; intro p hp; exact (entry.readGrant _ enrMember p (src.2 p hp)).1
  · rw [re]; intro p hp; exact (entry.readGrant _ stackMember p (returnPart.2 p hp)).1
  · rw [de]; intro p hp; exact (entry.writeGrant _ tableMember p (dst.2 p hp)).1

theorem refresh_copy1_completed {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : RefreshCopy1Ready initial ready final) :
    ∃ (out : Cpu) (trace : List Discv5.Copy.X86_64.Observation) (events : List Access),
      Discv5.Copy.X86_64.Completed (refreshCopy1Call initial ready final) out trace ∧
      Replay initial.rip (continuation initial) (refreshCopy1Call initial ready final) events out ∧
      events.length = 36 ∧ out.rip = sitePC initial.rip ⟨92, by decide⟩ ∧ out.ms = none ∧
      out.regs.rsp = initial.regs.rsp - 88#64 ∧
      Discv5.Copy.X86_64.readBytes out.mem ready.regs.r12 32 =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes (refreshCopy1Call initial ready final).mem (enrBase initial) 32) := by
  have ce := refresh_copy1_entry entry zeroFacts facts
  have regs := refresh_copy1_registers facts
  obtain ⟨out, trace, complete, live, count⟩ := (X86_64.discv5_copy.equal.termination (copyAuthority g) _ ce).1
  have abi := X86_64.discv5_copy.equal.abi (copyAuthority g) _ _ _ ce complete
  have reference := X86_64.discv5_copy.equal.reference (copyAuthority g) _ _ _ ce complete
  have run := complete.1
  rw [regs.2.2.2.2.1] at run
  obtain ⟨events, lifted, length⟩ := inline_copy entry run
  have size : events.length = 36 := by rw [length, count, regs.2.2.1]; decide +kernel
  have sp : out.regs.rsp = initial.regs.rsp - 88#64 := by rw [abi.2.1, regs.2.2.2.1]; bv_decide
  refine ⟨out, trace, events, complete, lifted, size, abi.2.2.trans (refresh_copy1_return initial ready final), live, sp, ?_⟩
  simpa [regs.1, regs.2.1, regs.2.2.1] using reference.1

theorem refresh_copy1_return_cursor {g : Grants} {initial ready final out : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : RefreshCopy1Ready initial ready final)
    {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (refreshCopy1Call initial ready final) out trace)
    (live : out.ms = none) : Cursor initial ⟨92, by decide⟩ out := by
  have ce := refresh_copy1_entry entry zeroFacts facts
  have regs := refresh_copy1_registers facts
  refine ⟨complete.2.trans (refresh_copy1_return initial ready final), live, ?_⟩
  change memoryImage initial.rip out.mem = Image.x86_64
  rw [← entry.ownImage]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  have member : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have pos := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (List.mem_range.mp hi)
  have slot := zero_slot_region entry zeroFacts
  have outside : ¬(Discv5.Copy.X86_64.destination (refreshCopy1Call initial ready final)).Contains
      (initial.rip + BitVec.ofNat 64 i) := by
    intro hit
    apply entry.portableSeparate (tableLoan initial) (by simp) (callerCode initial)
      (List.mem_append_right _ member) _ _ pos
    apply slot.2
    have dest := forward_slice (⟨ready.regs.r12,448⟩ : Region) slot.1 0 32 (by omega) (by change 0+32 ≤ 448; omega)
    apply dest.2
    simpa [Discv5.Copy.X86_64.destination, regs.1, regs.2.2.1] using hit
  rw [(X86_64.discv5_copy.equal.memorySafety (copyAuthority g) _ _ _ ce complete).2 _ outside]
  apply refresh_copy1_mem_frame entry facts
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
theorem native_refresh_copy1_call {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨91, by decide⟩ (refreshCopy1Arg3 initial ready final)) :
    Replay initial.rip (continuation initial) (refreshCopy1Arg3 initial ready final)
      [observe (refreshCopy1Arg3 initial ready final) (instructionAt ⟨91, by decide⟩)] (refreshCopy1Call initial ready final) := by
  let i : Site := ⟨91, by decide⟩
  have member : childCode initial .copy ∈ codeRegions initial := by simp [codeRegions]
  have position : (childCode initial .copy).Contains (childPC initial.rip .copy) := by
    have pos := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (show 0 < childExtent .copy by decide +kernel)
    simpa [childCode] using pos
  have targetCanonical : canonical (childPC initial.rip .copy) = true := (entry.codeGrant _ member _ position).2
  have effect : step (instructionAt i) (refreshCopy1Arg3 initial ready final) = refreshCopy1Call initial ready final := by
    change step ⟨.call (.rel (-8897)), 5⟩ (refreshCopy1Arg3 initial ready final) = _
    have can : canonical ((refreshCopy1Arg3 initial ready final).rip + 5#64 + (-8897 : Val)) = true := by
      rw [cursor.pc, copy1_target]; exact targetCanonical
    rw [Discv5.Bucket.X86_64.call_effect _ _ cursor.live can, cursor.pc, copy1_target]
    have next : sitePC initial.rip ⟨91, by decide⟩ + 5#64 = sitePC initial.rip ⟨92, by decide⟩ := by
      apply site_add; decide +kernel
    rw [next]; rfl
  exact cursor.instruction entry effect rfl

theorem refresh_copy2_ready {g : Grants} {initial ready final out : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : RefreshCopy1Ready initial ready final)
    {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (refreshCopy1Call initial ready final) out trace)
    (live : out.ms = none) : Copy2Ready initial ready out := by
  have ce := refresh_copy1_entry entry zeroFacts facts
  have regs := refresh_copy1_registers facts
  have abi := X86_64.discv5_copy.equal.abi (copyAuthority g) _ _ _ ce complete
  have r12 := congrArg (fun c : Cpu => c.regs.r12) abi.1
  have rbx := congrArg (fun c : Cpu => c.regs.rbx) abi.1
  have df := congrArg (fun c : Cpu => c.flags.df) abi.1
  have stack : out.regs.rsp = initial.regs.rsp - 88#64 := by rw [abi.2.1, regs.2.2.2.1]; bv_decide
  have slot : out.regs.r12 = ready.regs.r12 := by
    simpa [Discv5.Copy.X86_64.kept, refreshCopy1Call, refreshCopy1Arg3, refreshCopy1Arg2, refreshCopy1Arg1,
      movePC, Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView_q, facts.slot] using r12
  have source : out.regs.rbx = enrBase initial := by
    simpa [Discv5.Copy.X86_64.kept, refreshCopy1Call, refreshCopy1Arg3, refreshCopy1Arg2, refreshCopy1Arg1,
      movePC, Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView_q, facts.source] using rbx
  have direction : out.flags.df = false := by
    change out.flags.df = (refreshCopy1Call initial ready final).flags.df at df
    exact df.trans regs.2.2.2.2.2.1
  refine ⟨live, direction, stack, slot, source, ?_⟩
  intro p outsideStack outsideTable outsideTimer
  have slotRegion := zero_slot_region entry zeroFacts
  have dest := forward_slice (⟨ready.regs.r12,448⟩ : Region) slotRegion.1 0 32 (by omega) (by change 0+32 ≤ 448; omega)
  have away : ¬(Discv5.Copy.X86_64.destination (refreshCopy1Call initial ready final)).Contains p := by
    intro hit
    apply outsideTable
    apply slotRegion.2
    apply dest.2
    simpa [Discv5.Copy.X86_64.destination, regs.1, regs.2.2.1] using hit
  rw [(X86_64.discv5_copy.equal.memorySafety (copyAuthority g) _ _ _ ce complete).2 _ away]
  exact refresh_copy1_mem_frame entry facts outsideStack outsideTable outsideTimer


theorem refresh_copy1_prepare {g : Grants} {initial ready final : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨88, by decide⟩ ready) :
    ∃ events, Replay initial.rip (continuation initial) ready events (refreshCopy1Arg3 initial ready final) ∧
      Cursor initial ⟨91, by decide⟩ (refreshCopy1Arg3 initial ready final) ∧ events.length = 3 := by
  obtain ⟨a, ac⟩ := cursor.moveAt (j := ⟨89, by decide⟩) entry .rdi .r12 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨89, by decide⟩ (refreshCopy1Arg1 initial ready final) at ac
  obtain ⟨b, bc⟩ := ac.moveAt (j := ⟨90, by decide⟩) entry .rsi .rbx 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨90, by decide⟩ (refreshCopy1Arg2 initial ready final) at bc
  obtain ⟨c, cc⟩ := bc.immAt (j := ⟨91, by decide⟩) entry .rdx 32 5 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨91, by decide⟩ (refreshCopy1Arg3 initial ready final) at cc
  exact ⟨_, (a.append b).append c, cc, by simp⟩

theorem refresh_copy1_facts {g : Grants} {initial child final found last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access} {i : Nat}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (refreshFitsCall initial found) last fs)
    (selected : findIndex initial enr = some i) :
    RefreshCopy1Ready initial (refreshCopyReady initial last) final := by
  have facts := refresh_zero_ready entry run equalDone done accepted fitsDone selected
  have regs := refresh_return_nonvolatile entry run equalDone done accepted fitsDone
  refine ⟨facts.live, facts.direction, facts.stackPointer, rfl, ?_, ?_⟩
  · simpa [refreshCopyReady, refreshResultTest, refreshResultSlot, refreshResultMove, testRegister, movePC,
      Cpu.setRip, Regs.get, Regs.set] using regs.2.1
  · intro p outside _ _
    exact facts.frame p outside

theorem refresh_copy1_record {g : Grants} {initial ready final out : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : RefreshCopy1Ready initial ready final)
    {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (refreshCopy1Call initial ready final) out trace)
    (record : ready.regs.rbp = recordBase initial) : out.regs.rbp = recordBase initial := by
  have keep := copy_keeps_record (refresh_copy1_entry entry zeroFacts facts) complete
  simpa [refreshCopy1Call, refreshCopy1Arg3, refreshCopy1Arg2, refreshCopy1Arg1, movePC,
    Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView_q, record] using keep

theorem refresh_copy1_from_return {g : Grants} {initial child final found last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access} {i : Nat}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (refreshFitsCall initial found) last fs)
    (selected : findIndex initial enr = some i) (allowed : last.regs.rax ≠ 0#64) :
    ∃ out childTrace trace,
      Discv5.Copy.X86_64.Completed (refreshCopy1Call initial (refreshCopyReady initial last) final) out childTrace ∧
      Replay initial.rip (continuation initial) last trace out ∧ Cursor initial ⟨92, by decide⟩ out ∧
      Copy2Ready initial (refreshCopyReady initial last) out ∧ out.regs.rbp = recordBase initial ∧ trace.length = 45 := by
  have zeroFacts := refresh_zero_ready entry run equalDone done accepted fitsDone selected
  have facts := refresh_copy1_facts entry run equalDone done accepted fitsDone selected
  obtain ⟨before, path, cursor, pathLength⟩ := refresh_enter_copy entry run equalDone done accepted fitsDone allowed
  change Cursor initial ⟨88, by decide⟩ (refreshCopyReady initial last) at cursor
  obtain ⟨setup, prepared, callCursor, prepLength⟩ := refresh_copy1_prepare (final := final) entry cursor
  have call := native_refresh_copy1_call entry callCursor
  obtain ⟨out, childTrace, steps, complete, native, nativeLength, _, live, _, _⟩ := refresh_copy1_completed entry zeroFacts facts
  have outCursor := refresh_copy1_return_cursor entry zeroFacts facts complete live
  have outFacts := refresh_copy2_ready entry zeroFacts facts complete live
  have regs := refresh_return_nonvolatile entry run equalDone done accepted fitsDone
  have record : (refreshCopyReady initial last).regs.rbp = recordBase initial := by
    simpa [refreshCopyReady, refreshResultTest, refreshResultSlot, refreshResultMove, testRegister, movePC,
      Cpu.setRip, Regs.get, Regs.set] using regs.2.2.1
  have recordOut := refresh_copy1_record entry zeroFacts facts complete record
  exact ⟨out, childTrace, _, complete, ((path.append prepared).append call).append native, outCursor, outFacts, recordOut, by simp [pathLength, prepLength, nativeLength]⟩


theorem refresh_copy1_destination_frame {g : Grants} {initial ready final result : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : RefreshCopy1Ready initial ready final)
    {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (refreshCopy1Call initial ready final) result trace)
    {p : Address} (away : ¬(Discv5.Copy.X86_64.destination (refreshCopy1Call initial ready final)).Contains p)
    (outsidePush : ¬(stackSlice initial 96 8).Contains p) : result.mem.read p = ready.mem.read p := by
  have ce := refresh_copy1_entry entry zeroFacts facts
  rw [(X86_64.discv5_copy.equal.memorySafety (copyAuthority g) _ _ _ ce complete).2 _ away]
  change (((refreshCopy1Arg3 initial ready final).mem.writeSize .q ((refreshCopy1Arg3 initial ready final).regs.rsp - 8#64) _).read p) = _
  have sp : (refreshCopy1Arg3 initial ready final).regs.rsp = initial.regs.rsp - 88#64 := by
    change ready.regs.rsp = _; exact facts.stackPointer
  rw [sp, BitVec.sub_sub]
  change ((ready.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [Discv5.Bucket.X86_64.writeN_outside]
  intro i hi eq
  apply outsidePush
  have pos := Discv5.Bucket.X86_64.offset_in
    (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).1 hi
  simpa [stackSlice] using eq ▸ pos


theorem refresh_copy1_byte_frame {g : Grants} {initial ready final result : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : RefreshCopy1Ready initial ready final)
    {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (refreshCopy1Call initial ready final) result trace)
    {p : Address} (outsideTable : ¬(tableLoan initial).Contains p)
    (outsidePush : ¬(stackSlice initial 96 8).Contains p) : result.mem.read p = ready.mem.read p := by
  have regs := refresh_copy1_registers facts
  have slot := zero_slot_region entry zeroFacts
  have dest := forward_slice (⟨ready.regs.r12,448⟩ : Region) slot.1 0 32 (by omega) (by change 0+32 ≤ 448; omega)
  have away : ¬(Discv5.Copy.X86_64.destination (refreshCopy1Call initial ready final)).Contains p := by
    intro hit; apply outsideTable; apply slot.2; apply dest.2
    simpa [Discv5.Copy.X86_64.destination, regs.1, regs.2.2.1] using hit
  exact refresh_copy1_destination_frame entry zeroFacts facts complete away outsidePush

theorem refresh_copy1_slot_frame {g : Grants} {initial ready final result : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : RefreshCopy1Ready initial ready final)
    {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (refreshCopy1Call initial ready final) result trace)
    {p : Address} (outsideTable : ¬(⟨ready.regs.r12,448⟩ : Region).Contains p)
    (outsidePush : ¬(stackSlice initial 96 8).Contains p) : result.mem.read p = ready.mem.read p := by
  have ce := refresh_copy1_entry entry zeroFacts facts
  have regs := refresh_copy1_registers facts
  have slot := zero_slot_region entry zeroFacts
  have dest := forward_slice (⟨ready.regs.r12,448⟩ : Region) slot.1 0 32 (by omega) (by change 0+32 ≤ 448; omega)
  have away : ¬(Discv5.Copy.X86_64.destination (refreshCopy1Call initial ready final)).Contains p := by
    intro hit; apply outsideTable; apply dest.2
    simpa [Discv5.Copy.X86_64.destination, regs.1, regs.2.2.1] using hit
  rw [(X86_64.discv5_copy.equal.memorySafety (copyAuthority g) _ _ _ ce complete).2 _ away]
  change (((refreshCopy1Arg3 initial ready final).mem.writeSize .q ((refreshCopy1Arg3 initial ready final).regs.rsp - 8#64) _).read p) = _
  have sp : (refreshCopy1Arg3 initial ready final).regs.rsp = initial.regs.rsp - 88#64 := by
    change ready.regs.rsp = _; exact facts.stackPointer
  rw [sp, BitVec.sub_sub]
  change ((ready.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [Discv5.Bucket.X86_64.writeN_outside]
  intro i hi eq
  apply outsidePush
  have pos := Discv5.Bucket.X86_64.offset_in
    (stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).1 hi
  simpa [stackSlice] using eq ▸ pos


theorem refresh_ready_above {g : Grants} {initial child final found last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (refreshFitsCall initial found) last fs)
    {p : Address} (hp : AboveFrame initial p) : (refreshCopyReady initial last).mem.read p = child.mem.read p := by
  have away := above_disjoint entry hp
  have fitsStable := (X86_64.discv5_ip_fits.equal.memorySafety (fitsAuthority g) _ _ _
    (refresh_fits_entry entry run equalDone done accepted) fitsDone).2
  have findStable := (X86_64.discv5_node_find.equal.memorySafety (findAuthority g) _ _ _
    (find_entry entry run equalDone) done).2
  have equalStable := ((X86_64.discv5_equal.equal.memorySafety (equalAuthority g) _
    (equal_entry entry run)).1 final sites equalDone.1).1
  change last.mem.read p = _
  rw [fitsStable p (by rw [(refresh_fits_regions entry run equalDone done).2.2.2.2.2.2.2.1]; exact away.1)]
  change (((refreshArg4 initial found).mem.writeSize .q ((refreshArg4 initial found).regs.rsp - 8#64) _).read p) = _
  have sp : (refreshArg4 initial found).regs.rsp = initial.regs.rsp - 88#64 :=
    (find_result_frame entry run equalDone done).2.1
  rw [sp, BitVec.sub_sub]
  change ((found.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [push_outside entry away.2.2]
  rw [findStable p (by rw [(find_regions entry run equalDone).2.2.2.2.2.1]; exact away.2.1)]
  change ((final.mem.writeSize .q ((findArg2 initial final).regs.rsp - 8#64) _).read p) = _
  have sp' : (findArg2 initial final).regs.rsp = initial.regs.rsp - 88#64 := by
    change final.regs.rsp = _
    exact equal_return_stack entry run equalDone
  rw [sp', BitVec.sub_sub]
  change ((final.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [push_outside entry away.2.2, equalStable]
  change ((child.mem.writeSize .q ((equalArg4 initial child).regs.rsp - 8#64) _).read p) = _
  rw [(equal_arguments entry run).2.2.2, BitVec.sub_sub]
  change ((child.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  exact push_outside entry away.2.2 _ _

theorem refresh_saved {g : Grants} {initial ready zero one two three four child : Cpu}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (zeroFacts : ZeroReady initial ready)
    (facts1 : RefreshCopy1Ready initial ready zero) (facts2 : Copy2Ready initial ready one)
    (facts3 : Copy2Ready initial ready two) (facts4 : Copy2Ready initial ready three)
    (record : three.regs.rbp = recordBase initial)
    {t1 t2 t3 t4 : List Discv5.Copy.X86_64.Observation}
    (c1 : Discv5.Copy.X86_64.Completed (refreshCopy1Call initial ready zero) one t1)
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
    rw [copy4_byte_frame entry zeroFacts facts4 record c4 tableAway disjoint.2.2,
      copy3_byte_frame entry zeroFacts facts3 c3 tableAway disjoint.2.2,
      copy2_byte_frame entry zeroFacts facts2 c2 tableAway disjoint.2.2,
      refresh_copy1_byte_frame entry zeroFacts facts1 c1 tableAway disjoint.2.2,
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
    rw [copy4_byte_frame entry zeroFacts facts4 record c4 tableAway disjoint.2.2,
      copy3_byte_frame entry zeroFacts facts3 c3 tableAway disjoint.2.2,
      copy2_byte_frame entry zeroFacts facts2 c2 tableAway disjoint.2.2,
      refresh_copy1_byte_frame entry zeroFacts facts1 c1 tableAway disjoint.2.2,
      prior _ above]


theorem finish_nonvolatile (initial adjusted : Cpu) : Nonvolatile initial (finishState initial adjusted) :=
  ⟨(finish_registers initial adjusted).2.1, (finish_registers initial adjusted).2.2.1,
    (finish_registers initial adjusted).2.2.2.1, (finish_registers initial adjusted).2.2.2.2.1,
    (finish_registers initial adjusted).2.2.2.2.2.1, (finish_registers initial adjusted).2.2.2.2.2.2.1⟩

theorem refresh_copy1_slot_overlay {g : Grants} {initial ready setup first : Cpu}
    (entry : Entry g initial enr) (zeroFacts : ZeroReady initial ready)
    (facts : RefreshCopy1Ready initial ready setup)
    {trace : List Discv5.Copy.X86_64.Observation}
    (done : Discv5.Copy.X86_64.Completed (refreshCopy1Call initial ready setup) first trace) :
    ∀ i < 448, first.mem.read (ready.regs.r12 + BitVec.ofNat 64 i) =
      if 0 ≤ i ∧ i < 0+32 then initial.mem.read (enrBase initial + BitVec.ofNat 64 (i-0))
      else ready.mem.read (ready.regs.r12 + BitVec.ofNat 64 i) := by
  have regs := refresh_copy1_registers facts
  refine slot_copy_overlay (refresh_copy1_entry entry zeroFacts facts) done ready.regs.r12
    (enrBase initial) 0 32 ready.mem initial.mem ?_ ?_ ?_ (zero_slot_region entry zeroFacts).1 (by decide) ?_
  · simpa using regs.1
  · rw [regs.2.2.1]; rfl
  · rw [regs.2.1]
    apply copy_read_congr
    intro i hi
    have member : enrInput initial ∈ readRegions initial := by simp [readRegions]
    have pos : (enrInput initial).Contains (enrBase initial + BitVec.ofNat 64 i) :=
      Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) (by change i < 128; omega)
    have away := enr_outside entry pos
    exact refresh_copy1_mem_frame entry facts away.1 away.2.1 away.2.2
  · intro i hi away
    exact refresh_copy1_destination_frame entry zeroFacts facts done away (slot_push_outside entry zeroFacts hi)

theorem refresh_copy3_endpoint_byte {g : Grants} {initial child ready setup first second : Cpu}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (zeroFacts : ZeroReady initial ready) (facts0 : RefreshCopy1Ready initial ready setup)
    (facts1 : Copy2Ready initial ready first) (facts2 : Copy2Ready initial ready second)
    {t1 t2 : List Discv5.Copy.X86_64.Observation}
    (c1 : Discv5.Copy.X86_64.Completed (refreshCopy1Call initial ready setup) first t1)
    (c2 : Discv5.Copy.X86_64.Completed (copy2Call initial first) second t2)
    (stable : ∀ p, (stackSlice initial 88 32).Contains p → ready.mem.read p = child.mem.read p)
    {i : Nat} (within : i < 32) :
    (copy3Call initial second).mem.read (initial.regs.rsp-88#64 + BitVec.ofNat 64 i) =
      endpointByte (Discv5.ENREndpoint.reference
        (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).2 i := by
  have slice := stack_slice_nat entry (offset := 88) (width := 32) (by omega) (by omega)
  have pos : (stackSlice initial 88 32).Contains (initial.regs.rsp-88#64 + BitVec.ofNat 64 i) :=
    Discv5.Bucket.X86_64.offset_in slice.1 within
  have awayPush := (scratch_disjoint entry pos).2
  have awayTable : ¬(tableLoan initial).Contains (initial.regs.rsp-88#64 + BitVec.ofNat 64 i) := by
    intro hit
    exact entry.portableSeparate (tableLoan initial) (by simp) (stack initial)
      (List.mem_append_left _ (by simp)) _ hit (slice.2 _ pos)
  change (((copy3Arg3 initial second).mem.writeSize .q ((copy3Arg3 initial second).regs.rsp - 8#64) _).read _) = _
  have sp : (copy3Arg3 initial second).regs.rsp = initial.regs.rsp - 88#64 := facts2.stackPointer
  rw [sp, BitVec.sub_sub]
  change ((second.mem.writeN (initial.regs.rsp - 96#64) _ 8).read _) = _
  rw [push_outside entry awayPush, copy2_byte_frame entry zeroFacts facts1 c2 awayTable awayPush,
    refresh_copy1_byte_frame entry zeroFacts facts0 c1 awayTable awayPush, stable _ pos,
    read_endpoint_byte _ _ within]
  have value := congrArg Prod.snd run.2.2.2.2
  rw [endpoint_fields entry] at value
  change readEndpoint child.mem (Discv5.ENREndpoint.X86_64.destination (endpointCallState initial)) = _ at value
  rw [Discv5.ENREndpoint.X86_64.destination, (endpoint_call_registers initial).2.1] at value
  rw [value]

theorem refresh_copy_finish {g : Grants} {initial child final found last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access} {i : Nat}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (refreshFitsCall initial found) last fs)
    (selected : findIndex initial enr = some i) (allowed : last.regs.rax ≠ 0#64) :
    ∃ finished trace,
      Replay initial.rip (continuation initial) last trace finished ∧
      finished.regs.rax = (refreshCopyReady initial last).regs.r12 ∧
      finished.regs.rsp = initial.regs.rsp + 8#64 ∧ finished.rip = continuation initial ∧ Nonvolatile initial finished ∧
      (∀ p, ¬(stack initial).Contains p → ¬(tableLoan initial).Contains p →
        finished.mem.read p = last.mem.read p) ∧
      (∀ p, ¬(stack initial).Contains p →
        ¬(⟨(refreshCopyReady initial last).regs.r12,448⟩ : Region).Contains p →
        finished.mem.read p = last.mem.read p) ∧
      Discv5.Copy.X86_64.readBytes finished.mem ((refreshCopyReady initial last).regs.r12 + 144#64) (recordLength initial) =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes initial.mem (payloadBase initial) (recordLength initial)) ∧
      trace.length = 147 + recordLength initial ∧
      ∀ j < 448, finished.mem.read ((refreshCopyReady initial last).regs.r12 + BitVec.ofNat 64 j) =
        refreshedByte initial enr (Discv5.ENREndpoint.reference
          (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).2
          (refreshCopyReady initial last).regs.r12 j := by
  have zeroFacts := refresh_zero_ready entry run equalDone done accepted fitsDone selected
  obtain ⟨first, firstTrace, path1, firstDone, run1, cursor1, facts1, record1, firstLength⟩ :=
    refresh_copy1_from_return entry run equalDone done accepted fitsDone selected allowed
  obtain ⟨setup2, prep2, cursor2, prepLength2⟩ := copy2_prepare entry cursor1
  have call2 := native_copy2_call entry cursor2
  obtain ⟨second, secondTrace, steps2, done2, run2, copyLength2, _, live2, _, _⟩ := copy2_completed entry zeroFacts facts1
  have next2 := copy2_return_cursor entry zeroFacts facts1 done2 live2
  have facts2 := copy3_ready entry zeroFacts facts1 done2 live2
  have record2 := copy2_record entry zeroFacts facts1 done2 record1
  obtain ⟨setup3, prep3, cursor3, prepLength3⟩ := copy3_prepare entry next2
  have call3 := native_copy3_call entry cursor3
  obtain ⟨third, thirdTrace, steps3, done3, run3, copyLength3, _, live3, _, _⟩ := copy3_completed entry zeroFacts facts2
  have next3 := copy3_return_cursor entry zeroFacts facts2 done3 live3
  have facts3 := copy4_ready entry zeroFacts facts2 done3 live3
  have record3 := copy3_record entry zeroFacts facts2 done3 record2
  obtain ⟨fields, writeFields, cursor4, fieldLength⟩ := install_fields entry zeroFacts next3 facts3.slot
  obtain ⟨setup4, prep4, cursor5, prepLength4⟩ := copy4_prepare entry cursor4
  have call4 := native_copy4_call entry cursor5
  obtain ⟨fourth, fourthTrace, steps4, done4, run4, copyLength4, _, live4, _, copiedPayload⟩ := copy4_completed entry zeroFacts facts3 record3
  have next4 := copy4_return_cursor entry zeroFacts facts3 record3 done4 live4
  have facts0 := refresh_copy1_facts entry run equalDone done accepted fitsDone selected
  have saved := refresh_saved entry run zeroFacts facts0 facts1 facts2 facts3 record3 firstDone done2 done3 done4
    (fun p hp => refresh_ready_above entry run equalDone done accepted fitsDone hp)
  have slot := copy4_slot entry zeroFacts facts3 record3 done4
  have sp := (copy4_registers entry zeroFacts facts3 record3).2.2.2.1
  have abi := X86_64.discv5_copy.equal.abi (copyAuthority g) _ _ _
    (copy4_entry entry zeroFacts facts3 record3) done4
  have fourthStack : fourth.regs.rsp = initial.regs.rsp - 88#64 := by rw [abi.2.1, sp]; bv_decide
  obtain ⟨tail, exit, value, stack, tailLength⟩ := install_finish entry next4 fourthStack slot saved.1 saved.2
  have whole := (((((((((run1.append prep2).append call2).append run2).append prep3).append call3).append run3).append writeFields).append prep4).append call4).append run4
  refine ⟨_, _, whole.append exit, value, stack, rfl, finish_nonvolatile _ _, ?_, ?_, ?_, ?_, ?_⟩
  · intro p awayStack awayTable
    have awayPush : ¬(stackSlice initial 96 8).Contains p := by
      intro hit
      exact awayStack ((stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).2 p hit)
    change fourth.mem.read p = last.mem.read p
    rw [copy4_byte_frame entry zeroFacts facts3 record3 done4 awayTable awayPush,
      copy3_byte_frame entry zeroFacts facts2 done3 awayTable awayPush,
      copy2_byte_frame entry zeroFacts facts1 done2 awayTable awayPush,
      refresh_copy1_byte_frame entry zeroFacts facts0 firstDone awayTable awayPush]
    rfl
  · intro p awayStack awaySlot
    have awayPush : ¬(stackSlice initial 96 8).Contains p := by
      intro hit
      exact awayStack ((stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)).2 p hit)
    change fourth.mem.read p = last.mem.read p
    rw [copy4_slot_frame entry zeroFacts facts3 record3 done4 awaySlot awayPush,
      copy3_slot_frame entry zeroFacts facts2 done3 awaySlot awayPush,
      copy2_slot_frame entry zeroFacts facts1 done2 awaySlot awayPush,
      refresh_copy1_slot_frame entry zeroFacts facts0 firstDone awaySlot awayPush]
    rfl
  · change Discv5.Copy.X86_64.readBytes fourth.mem ((refreshCopyReady initial last).regs.r12+144#64) (recordLength initial) = _
    rw [copiedPayload, copy4_source_original entry zeroFacts facts3]
  · simp [whole, firstLength, prepLength2, prepLength3, prepLength4, fieldLength,
      copyLength2, copyLength3, copyLength4, tailLength]
    omega
  · intro j within
    let ready := refreshCopyReady initial last
    have valid := (zero_slot_region entry zeroFacts).1
    change fourth.mem.read (ready.regs.r12 + BitVec.ofNat 64 j) = _
    rw [copy4_slot_overlay entry zeroFacts facts3 record3 done4 j within,
      slot_field_values entry zeroFacts facts3 record3,
      slot_write_overlay valid _ _ (off := 136) (width := 8) (by decide) (by decide) within,
      slot_write_overlay valid _ _ (off := 112) (width := 8) (by decide) (by decide) within,
      copy3_slot_overlay entry zeroFacts facts2 done3 j within,
      copy2_slot_overlay entry zeroFacts facts1 done2 j within,
      refresh_copy1_slot_overlay entry zeroFacts facts0 firstDone j within]
    simp only [refreshedByte, slotWordByte, Nat.zero_le, true_and, Nat.zero_add, Nat.sub_zero]
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rename_i hit
            exact refresh_copy3_endpoint_byte entry run zeroFacts facts0 facts1 facts2 firstDone done2
              (fun p hp => by
                change last.mem.read p = child.mem.read p
                have frame := (X86_64.discv5_ip_fits.equal.memorySafety (fitsAuthority g) _ _ _
                  (refresh_fits_entry entry run equalDone done accepted) fitsDone).2
                rw [frame p (by
                  rw [(refresh_fits_regions entry run equalDone done).2.2.2.2.2.2.2.1]
                  exact scratch_fits_disjoint entry hp)]
                exact refresh_fits_scratch entry run equalDone done hp) (by omega)
          · split
            · rename_i hit
              rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 32 + (j - 32) = j by omega]
            · split
              · rfl
              · change last.mem.read (ready.regs.r12 + BitVec.ofNat 64 j) = _
                apply (refresh_return_frame entry run equalDone done accepted fitsDone).2.2.2
                intro hit
                have region := zero_slot_region entry zeroFacts
                exact entry.portableSeparate (tableLoan initial) (by simp) (Discv5.NodeAdd.X86_64.stack initial)
                  (List.mem_append_left _ (by simp)) _ (region.2 _ (Discv5.Bucket.X86_64.offset_in region.1 within)) hit

theorem saved_from_above {g : Grants} {initial child s : Cpu} (entry : Entry g initial enr)
    (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (prior : ∀ p, AboveFrame initial p → s.mem.read p = child.mem.read p) :
    (∀ i < 6, s.mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i)) ∧
      s.mem.readSize .q initial.regs.rsp = continuation initial := by
  constructor
  · intro i hi
    rw [← returned_saved_word entry run hi]
    apply Discv5.Bucket.X86_64.read_word_unchanged
    intro j hj
    exact prior _ (spill_above entry hi hj)
  · rw [← returned_return_slot entry run]
    apply Discv5.Bucket.X86_64.read_word_unchanged
    intro j hj
    exact prior _ (return_above entry hj)

theorem retain_finish {g : Grants} {initial s : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨109, by decide⟩ s)
    (stack : s.regs.rsp = initial.regs.rsp - 88#64)
    (saved : ∀ i < 6, s.mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i))
    (link : s.mem.readSize .q initial.regs.rsp = continuation initial) :
    ∃ events finished, Replay initial.rip (continuation initial) s events finished ∧
      finished.regs.rax = s.regs.rax ∧ finished.regs.rsp = initial.regs.rsp + 8#64 ∧ finished.rip = continuation initial ∧ Nonvolatile initial finished ∧ finished.mem = s.mem ∧ events.length = 8 := by
  have release := release_frame entry cursor
  let adjusted := releaseFrame s (sitePC initial.rip ⟨110, by decide⟩)
  have sp : adjusted.regs.rsp = spillAddress initial 6 := by
    change s.regs.rsp + 40#64 = _
    rw [stack]
    change (initial.regs.rsp - 88#64) + 40#64 = initial.regs.rsp - 48#64
    bv_decide
  have zero : afterPop initial adjusted 0 = adjusted := by
    change {adjusted with regs := {adjusted.regs with rsp := spillAddress initial 6}} = _
    rw [← sp]
  have endPath := finish entry release.2.live release.2.image saved link
  change Replay initial.rip (continuation initial) (afterPop initial adjusted 0) _ (finishState initial adjusted) at endPath
  rw [zero] at endPath
  have regs := finish_registers initial adjusted
  refine ⟨_, _, release.1.append endPath, ?_, regs.1, rfl, finish_nonvolatile _ _, rfl, ?_⟩
  · simpa [adjusted, releaseFrame, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.writeView_q] using regs.2.2.2.2.2.2.2
  · simp [popTrace]

theorem refresh_denied_finish {g : Grants} {initial child final found last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (refreshFitsCall initial found) last fs)
    (denied : last.regs.rax = 0#64) :
    ∃ finished trace, Replay initial.rip (continuation initial) last trace finished ∧
      finished.regs.rax = found.regs.rax ∧ finished.regs.rsp = initial.regs.rsp + 8#64 ∧ finished.rip = continuation initial ∧ Nonvolatile initial finished ∧
      (∀ p, ¬(stack initial).Contains p → finished.mem.read p = initial.mem.read p) ∧ trace.length = 12 := by
  have branch := refresh_result_decision entry run equalDone done accepted fitsDone
  dsimp only at branch
  simp only [denied, if_pos] at branch
  obtain ⟨before, path, cursor, pathLength⟩ := branch
  let s := (refreshResultTest initial last).setRip (sitePC initial.rip ⟨109, by decide⟩)
  have prior : ∀ p, AboveFrame initial p → s.mem.read p = child.mem.read p := by
    intro p hp
    exact refresh_ready_above entry run equalDone done accepted fitsDone hp
  have saved := saved_from_above entry run prior
  have frame := refresh_return_frame entry run equalDone done accepted fitsDone
  have sp : s.regs.rsp = initial.regs.rsp - 88#64 := frame.2.2.1
  obtain ⟨tail, finished, execution, value, stack, rip, kept, memory, tailLength⟩ := retain_finish entry cursor sp saved.1 saved.2
  have regs := refresh_return_nonvolatile entry run equalDone done accepted fitsDone
  have result : s.regs.rax = found.regs.rax := by
    simpa [s, refreshResultTest, refreshResultSlot, refreshResultMove, testRegister, movePC,
      Cpu.setRip, Regs.get, Regs.set] using regs.1
  refine ⟨finished, _, path.append execution, value.trans result, stack, rip, kept, ?_, ?_⟩
  · intro p outside
    rw [memory]
    change last.mem.read p = _
    have frame := (X86_64.discv5_ip_fits.equal.memorySafety (fitsAuthority g) _ _ _
      (refresh_fits_entry entry run equalDone done accepted) fitsDone).2
    rw [frame p (by
      rw [(refresh_fits_regions entry run equalDone done).2.2.2.2.2.2.2.1]
      intro hit
      exact outside ((stack_slice_nat entry (offset := 192) (width := 96) (by omega) (by omega)).2 p hit))]
    exact refresh_fits_mem_outside entry run equalDone done outside
  · simp [pathLength, tailLength]

theorem found_above {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    {p : Address} (hp : AboveFrame initial p) : found.mem.read p = child.mem.read p := by
  have away := above_disjoint entry hp
  have findStable := (X86_64.discv5_node_find.equal.memorySafety (findAuthority g) _ _ _
    (find_entry entry run equalDone) done).2
  have equalStable := ((X86_64.discv5_equal.equal.memorySafety (equalAuthority g) _
    (equal_entry entry run)).1 final sites equalDone.1).1
  rw [findStable p (by rw [(find_regions entry run equalDone).2.2.2.2.2.1]; exact away.2.1)]
  change ((final.mem.writeSize .q ((findArg2 initial final).regs.rsp - 8#64) _).read p) = _
  have sp : (findArg2 initial final).regs.rsp = initial.regs.rsp - 88#64 := by
    change final.regs.rsp = _
    exact equal_return_stack entry run equalDone
  rw [sp, BitVec.sub_sub]
  change ((final.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  rw [push_outside entry away.2.2, equalStable]
  change ((child.mem.writeSize .q ((equalArg4 initial child).regs.rsp - 8#64) _).read p) = _
  rw [(equal_arguments entry run).2.2.2, BitVec.sub_sub]
  change ((child.mem.writeN (initial.regs.rsp - 96#64) _ 8).read p) = _
  exact push_outside entry away.2.2 _ _

theorem known_retained_finish {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (present : found.regs.rax ≠ 0#64)
    (older : (knownLoaded initial found).regs.rcx.toNat ≤
      ((knownLoaded initial found).mem.readSize .q ((knownLoaded initial found).regs.r12 + 112#64)).toNat) :
    ∃ finished trace, Replay initial.rip (continuation initial) found trace finished ∧
      finished.regs.rax = found.regs.rax ∧ finished.regs.rsp = initial.regs.rsp + 8#64 ∧ finished.rip = continuation initial ∧ Nonvolatile initial finished ∧
      (∀ p, ¬(stack initial).Contains p → finished.mem.read p = initial.mem.read p) ∧ trace.length = 14 := by
  have branch := known_decision entry run equalDone done present
  dsimp only at branch
  simp only [older, if_true] at branch
  obtain ⟨before, path, cursor, pathLength⟩ := branch
  let s := (knownCompared initial found).setRip (sitePC initial.rip ⟨109, by decide⟩)
  have prior : ∀ p, AboveFrame initial p → s.mem.read p = child.mem.read p := by
    intro p hp
    exact found_above entry run equalDone done hp
  have saved := saved_from_above entry run prior
  have sp : s.regs.rsp = initial.regs.rsp - 88#64 := (find_result_frame entry run equalDone done).2.1
  obtain ⟨tail, finished, execution, value, stack, rip, kept, memory, tailLength⟩ := retain_finish entry cursor sp saved.1 saved.2
  have result : s.regs.rax = found.regs.rax := by
    simp [s, knownCompared, knownLoaded, knownState, findResultTest, findResultMove, testRegister, movePC,
      Cpu.setRip, Regs.get, Regs.set]
  refine ⟨finished, _, path.append execution, value.trans result, stack, rip, kept, ?_, ?_⟩
  · intro p outside
    rw [memory]
    exact (find_result_frame entry run equalDone done).2.2 p outside
  · simp [pathLength, tailLength]

theorem native_known_completed {g : Grants} {initial child final found : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {i : Nat}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (accepted : (Discv5.ENREndpoint.reference
      (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (selected : findIndex initial enr = some i) :
    ∃ finished trace, Replay initial.rip (continuation initial) found trace finished ∧
      finished.regs.rax = slotAddress (view initial) i ∧ finished.regs.rsp = initial.regs.rsp + 8#64 ∧ finished.rip = continuation initial ∧ Nonvolatile initial finished ∧
      (∀ p, ¬(stack initial).Contains p → ¬(tableLoan initial).Contains p →
        finished.mem.read p = initial.mem.read p) ∧
      (∀ p, ¬(stack initial).Contains p →
        ¬(⟨slotAddress (view initial) i,448⟩ : Region).Contains p →
        finished.mem.read p = initial.mem.read p) ∧ trace.length ≤ 104870 := by
  have result := (refresh_selected_bucket entry run equalDone done selected).1
  have fit : i < 442 := find_in_range (table := view initial) (record := decodedRecord initial enr) selected
  have present : found.regs.rax ≠ 0#64 := result ▸ find_slot_nonzero entry fit
  by_cases old : (knownLoaded initial found).regs.rcx.toNat ≤
      ((knownLoaded initial found).mem.readSize .q ((knownLoaded initial found).regs.r12 + 112#64)).toNat
  · obtain ⟨finished, trace, path, value, stack, rip, kept, unchanged, pathLength⟩ := known_retained_finish entry run equalDone done present old
    refine ⟨finished, trace, path, value.trans result, stack, rip, kept, ?_, ?_, ?_⟩
    · intro p away _; exact unchanged p away
    · intro p away _; exact unchanged p away
    · omega
  · obtain ⟨before, path, cursor, pathLength⟩ := refresh_prepare entry run equalDone done present old
    have call := native_refresh_fits_call entry run equalDone done present old
    obtain ⟨last, childTrace, nativeTrace, complete, native, _, nativeBound, _, _, _, _, _⟩ :=
      native_refresh_fits_completed entry run equalDone done accepted
    by_cases denied : last.regs.rax = 0#64
    · obtain ⟨finished, tail, finish, value, stack, rip, kept, unchanged, tailLength⟩ := refresh_denied_finish entry run equalDone done accepted complete denied
      refine ⟨finished, _, ((path.append call).append native).append finish, value.trans result, stack, rip, kept, ?_, ?_, ?_⟩
      · intro p away _; exact unchanged p away
      · intro p away _; exact unchanged p away
      · simp only [List.length_append, List.length_cons, List.length_nil, pathLength, tailLength]
        have n := nativeBound
        change nativeTrace.length ≤ 104412 at n
        omega
    · obtain ⟨finished, tail, finish, value, stack, rip, kept, frame, slotFrame, payload, tailLength, _⟩ := refresh_copy_finish entry run equalDone done accepted complete selected denied
      have ready : (refreshCopyReady initial last).regs.r12 = slotAddress (view initial) i := by
        have regs := refresh_return_nonvolatile entry run equalDone done accepted complete
        simpa [refreshCopyReady, refreshResultTest, refreshResultSlot, refreshResultMove, testRegister, movePC,
          Cpu.setRip, Regs.get, Regs.set, regs.1] using result
      refine ⟨finished, _, ((path.append call).append native).append finish, value.trans ready, stack, rip, kept, ?_, ?_, ?_⟩
      · intro p awayTableStack awayTable
        rw [frame p awayTableStack awayTable]
        have mem := (X86_64.discv5_ip_fits.equal.memorySafety (fitsAuthority g) _ _ _
          (refresh_fits_entry entry run equalDone done accepted) complete).2
        rw [mem p (by
          rw [(refresh_fits_regions entry run equalDone done).2.2.2.2.2.2.2.1]
          intro hit
          exact awayTableStack ((stack_slice_nat entry (offset := 192) (width := 96) (by omega) (by omega)).2 p hit))]
        exact refresh_fits_mem_outside entry run equalDone done awayTableStack
      · intro p awayStack awaySlot
        rw [slotFrame p awayStack (by simpa [ready] using awaySlot)]
        have mem := (X86_64.discv5_ip_fits.equal.memorySafety (fitsAuthority g) _ _ _
          (refresh_fits_entry entry run equalDone done accepted) complete).2
        rw [mem p (by
          rw [(refresh_fits_regions entry run equalDone done).2.2.2.2.2.2.2.1]
          intro hit
          exact awayStack ((stack_slice_nat entry (offset := 192) (width := 96) (by omega) (by omega)).2 p hit))]
        exact refresh_fits_mem_outside entry run equalDone done awayStack
      · simp only [List.length_append, List.length_cons, List.length_nil, pathLength, tailLength]
        have n := nativeBound
        change nativeTrace.length ≤ 104412 at n
        have record := entry.recordBound
        omega

end Discv5.NodeAdd.X86_64
