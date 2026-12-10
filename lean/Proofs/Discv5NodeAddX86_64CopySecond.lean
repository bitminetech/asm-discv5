import Proofs.Discv5NodeAddX86_64CopyEntry

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def relative (src : GPR) (delta : Address) : Ea := {base := some src, disp := delta}

theorem Cursor.leaAt {g : Grants} {initial s : Cpu} {i j : Site} (entry : Entry g initial enr)
    (start : Cursor initial i s) (dst src : GPR) (delta : Address) (len : Nat)
    (op : instructionAt i = ⟨.lea .q dst (relative src delta), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := movePC s dst (s.regs.get src + delta) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  have offset : (relative src delta).offset s (s.rip + BitVec.ofNat 64 len) = s.regs.get src + delta := by
    simp [Ea.offset, relative]
  have effect : step (instructionAt i) s = movePC s dst (s.regs.get src + delta) (sitePC initial.rip j) := by
    rw [op, step_lea .q dst _ start.live rfl, offset, start.pc, site_add _ i j _ next]
    simp [movePC, Value.writeView_q]
  have obs : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect obs, ⟨rfl, start.live, start.image⟩⟩

def copy2Arg1 (initial out : Cpu) := movePC out .rdi (out.regs.r12 + 32#64) (sitePC initial.rip ⟨93, by decide⟩)
def copy2Arg2 (initial out : Cpu) := movePC (copy2Arg1 initial out) .rsi ((copy2Arg1 initial out).regs.rbx + 32#64) (sitePC initial.rip ⟨94, by decide⟩)
def copy2Arg3 (initial out : Cpu) := movePC (copy2Arg2 initial out) .rdx (Value.trunc .d 33) (sitePC initial.rip ⟨95, by decide⟩)
def copy2Call (initial out : Cpu) := ((copy2Arg3 initial out).push .q (sitePC initial.rip ⟨96, by decide⟩)).setRip (childPC initial.rip .copy)

theorem copy2_prepare {g : Grants} {initial out : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨92, by decide⟩ out) :
    ∃ events, Replay initial.rip (continuation initial) out events (copy2Arg3 initial out) ∧
      Cursor initial ⟨95, by decide⟩ (copy2Arg3 initial out) ∧ events.length = 3 := by
  obtain ⟨a, ac⟩ := cursor.leaAt (j := ⟨93, by decide⟩) entry .rdi .r12 32 5 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨93, by decide⟩ (copy2Arg1 initial out) at ac
  obtain ⟨b, bc⟩ := ac.leaAt (j := ⟨94, by decide⟩) entry .rsi .rbx 32 4 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨94, by decide⟩ (copy2Arg2 initial out) at bc
  obtain ⟨c, cc⟩ := bc.immAt (j := ⟨95, by decide⟩) entry .rdx 33 5 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨95, by decide⟩ (copy2Arg3 initial out) at cc
  exact ⟨_, (a.append b).append c, cc, by simp⟩

theorem copy2_target (base : Val) :
    sitePC base ⟨95, by decide⟩ + 5#64 + (-8916 : Val) = childPC base .copy := by
  simp [sitePC, offsets, childPC, childOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem native_copy2_call {g : Grants} {initial out : Cpu} (entry : Entry g initial enr)
    (cursor : Cursor initial ⟨95, by decide⟩ (copy2Arg3 initial out)) :
    Replay initial.rip (continuation initial) (copy2Arg3 initial out)
      [observe (copy2Arg3 initial out) (instructionAt ⟨95, by decide⟩)] (copy2Call initial out) := by
  let i : Site := ⟨95, by decide⟩
  have member : childCode initial .copy ∈ codeRegions initial := by simp [codeRegions]
  have position : (childCode initial .copy).Contains (childPC initial.rip .copy) := by
    have pos := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (show 0 < childExtent .copy by decide +kernel)
    simpa [childCode] using pos
  have targetCanonical : canonical (childPC initial.rip .copy) = true := (entry.codeGrant _ member _ position).2
  have effect : step (instructionAt i) (copy2Arg3 initial out) = copy2Call initial out := by
    change step ⟨.call (.rel (-8916)), 5⟩ (copy2Arg3 initial out) = _
    have can : canonical ((copy2Arg3 initial out).rip + 5#64 + (-8916 : Val)) = true := by
      rw [cursor.pc, copy2_target]; exact targetCanonical
    rw [Discv5.Bucket.X86_64.call_effect _ _ cursor.live can, cursor.pc, copy2_target]
    have next : sitePC initial.rip ⟨95, by decide⟩ + 5#64 = sitePC initial.rip ⟨96, by decide⟩ := by
      apply site_add; decide +kernel
    rw [next]; rfl
  exact cursor.instruction entry effect rfl

structure Copy2Ready (initial ready out : Cpu) : Prop where
  live : out.ms = none
  direction : out.flags.df = false
  stackPointer : out.regs.rsp = initial.regs.rsp - 88#64
  slot : out.regs.r12 = ready.regs.r12
  source : out.regs.rbx = enrBase initial
  frame : ∀ p, ¬(stack initial).Contains p → ¬(tableLoan initial).Contains p →
    ¬(refreshLoan initial).Contains p → out.mem.read p = initial.mem.read p

theorem copy2_ready {g : Grants} {initial ready final out : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy1Ready initial ready final)
    {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (copy1Call initial ready final) out trace)
    (live : out.ms = none) : Copy2Ready initial ready out := by
  have ce := copy1_entry entry zeroFacts facts
  have regs := copy1_registers facts
  have abi := X86_64.discv5_copy.equal.abi (copyAuthority g) _ _ _ ce complete
  have r12 := congrArg (fun c : Cpu => c.regs.r12) abi.1
  have rbx := congrArg (fun c : Cpu => c.regs.rbx) abi.1
  have df := congrArg (fun c : Cpu => c.flags.df) abi.1
  have stack : out.regs.rsp = initial.regs.rsp - 88#64 := by rw [abi.2.1, regs.2.2.2.1]; bv_decide
  have slot : out.regs.r12 = ready.regs.r12 := by
    simpa [Discv5.Copy.X86_64.kept, copy1Call, copy1Arg3, copy1Arg2, copy1Arg1,
      movePC, Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView_q, facts.slot] using r12
  have source : out.regs.rbx = enrBase initial := by
    simpa [Discv5.Copy.X86_64.kept, copy1Call, copy1Arg3, copy1Arg2, copy1Arg1,
      movePC, Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView_q, facts.source] using rbx
  have direction : out.flags.df = false := by
    change out.flags.df = (copy1Call initial ready final).flags.df at df
    exact df.trans regs.2.2.2.2.2.1
  refine ⟨live, direction, stack, slot, source, ?_⟩
  intro p outsideStack outsideTable outsideTimer
  have slotRegion := zero_slot_region entry zeroFacts
  have dest := forward_slice (⟨ready.regs.r12,448⟩ : Region) slotRegion.1 0 32 (by omega) (by change 0+32 ≤ 448; omega)
  have away : ¬(Discv5.Copy.X86_64.destination (copy1Call initial ready final)).Contains p := by
    intro hit
    apply outsideTable
    apply slotRegion.2
    apply dest.2
    simpa [Discv5.Copy.X86_64.destination, regs.1, regs.2.2.1] using hit
  rw [(X86_64.discv5_copy.equal.memorySafety (copyAuthority g) _ _ _ ce complete).2 _ away]
  exact copy1_mem_frame entry facts outsideStack outsideTable outsideTimer

theorem copy2_registers {initial ready out : Cpu} (facts : Copy2Ready initial ready out) :
    (copy2Call initial out).regs.rdi = ready.regs.r12 + 32#64 ∧
    (copy2Call initial out).regs.rsi = enrBase initial + 32#64 ∧
    (copy2Call initial out).regs.rdx = 33#64 ∧
    (copy2Call initial out).regs.rsp = initial.regs.rsp - 96#64 ∧
    (copy2Call initial out).rip = childPC initial.rip .copy ∧
    (copy2Call initial out).flags.df = false ∧ (copy2Call initial out).ms = none := by
  simp [copy2Call, copy2Arg3, copy2Arg2, copy2Arg1, movePC, Cpu.push, Cpu.setRip, Cpu.setReg,
    Regs.get, Regs.set, Value.writeView_q, Value.trunc, Size.mask, facts.slot, facts.source,
    facts.stackPointer, facts.direction, facts.live, BitVec.sub_sub]

theorem copy2_return (initial out : Cpu) :
    Discv5.Copy.X86_64.continuation (copy2Call initial out) = sitePC initial.rip ⟨96, by decide⟩ := by
  unfold Discv5.Copy.X86_64.continuation copy2Call
  change (((copy2Arg3 initial out).mem.writeSize .q ((copy2Arg3 initial out).regs.rsp - 8#64)
    (sitePC initial.rip ⟨96, by decide⟩)).readSize .q ((copy2Arg3 initial out).regs.rsp - 8#64)) = _
  exact Discv5.Bucket.X86_64.read_write_word _ _ _

theorem copy2_mem_frame {g : Grants} {initial ready out : Cpu} (entry : Entry g initial enr)
    (facts : Copy2Ready initial ready out) {p : Address} (outsideStack : ¬(stack initial).Contains p)
    (outsideTable : ¬(tableLoan initial).Contains p) (outsideTimer : ¬(refreshLoan initial).Contains p) :
    (copy2Call initial out).mem.read p = initial.mem.read p := by
  change (((copy2Arg3 initial out).mem.writeSize .q ((copy2Arg3 initial out).regs.rsp - 8#64) _).read p) = _
  have sp : (copy2Arg3 initial out).regs.rsp = initial.regs.rsp - 88#64 := by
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

theorem copy2_image {g : Grants} {initial ready out : Cpu} (entry : Entry g initial enr)
    (facts : Copy2Ready initial ready out) :
    Discv5.Copy.X86_64.ImageLoaded (childPC initial.rip .copy) (copy2Call initial out).mem := by
  have original := entry.copyImage
  unfold Discv5.Copy.X86_64.ImageLoaded Discv5.Copy.X86_64.memoryImage at original ⊢
  rw [← original]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  apply copy2_mem_frame entry facts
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

theorem copy2_return_outside {g : Grants} {initial : Cpu} (entry : Entry g initial enr) :
    ¬ (childCode initial .copy).Contains (sitePC initial.rip ⟨96, by decide⟩) := by
  intro hit
  have low := entry.codeBelow
  have caller : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have high : initial.rip.toNat + 449 ≤ 2^64 := entry.codeValid _ caller
  have ret : (sitePC initial.rip ⟨96, by decide⟩).toNat = initial.rip.toNat + 372 := by
    change (initial.rip + 372#64).toNat = _
    rw [BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  have base : (childPC initial.rip .copy).toNat = initial.rip.toNat - 8544 := by
    change (initial.rip - 8544#64).toNat = _
    rw [BitVec.toNat_sub_of_le (by change 8544 ≤ initial.rip.toNat; omega)]
    rfl
  change (childPC initial.rip .copy).toNat ≤ (sitePC initial.rip ⟨96, by decide⟩).toNat ∧
    (sitePC initial.rip ⟨96, by decide⟩).toNat < (childPC initial.rip .copy).toNat + Discv5.Copy.Image.x86_64.length at hit
  rw [base, ret] at hit
  have size : Discv5.Copy.Image.x86_64.length = 9 := by decide +kernel
  omega

theorem copy2_entry {g : Grants} {initial ready out : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready out) :
    Discv5.Copy.X86_64.Entry (copyAuthority g) (copy2Call initial out) := by
  have regs := copy2_registers facts
  have slot := zero_slot_region entry zeroFacts
  have codeMember : childCode initial .copy ∈ codeRegions initial := by simp [codeRegions]
  have callerMember : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have stackMember : stack initial ∈ readRegions initial := by simp [readRegions]
  have enrMember : enrInput initial ∈ readRegions initial := by simp [readRegions]
  have tableMember : tableLoan initial ∈ writeRegions initial := by simp [writeRegions]
  have returnPart := stack_slice_nat entry (offset := 96) (width := 8) (by omega) (by omega)
  have sourcePart := forward_slice (enrInput initial) (entry.readValid _ enrMember) 32 33 (by omega) (by simp [enrInput])
  have destPart := forward_slice (⟨ready.regs.r12,448⟩ : Region) slot.1 32 33 (by omega) (by change 32 + 33 ≤ 448; omega)
  have retInside : (callerCode initial).Contains (sitePC initial.rip ⟨96, by decide⟩) := by
    have h := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ callerMember) (show 372 < 449 by decide)
    simpa [sitePC, offsets, callerCode] using h
  have retPermit := entry.codeGrant _ callerMember _ retInside
  have ce : Discv5.Copy.X86_64.code (copy2Call initial out) = childCode initial .copy := by
    simp [Discv5.Copy.X86_64.code, childCode, childExtent, regs]
  have se : Discv5.Copy.X86_64.source (copy2Call initial out) = ⟨enrBase initial + 32#64,33⟩ := by
    simp [Discv5.Copy.X86_64.source, regs]
  have de : Discv5.Copy.X86_64.destination (copy2Call initial out) = ⟨ready.regs.r12 + 32#64,33⟩ := by
    simp [Discv5.Copy.X86_64.destination, regs]
  have re : Discv5.Copy.X86_64.stack (copy2Call initial out) = stackSlice initial 96 8 := by
    simp [Discv5.Copy.X86_64.stack, stackSlice, regs]
  have src : (⟨enrBase initial + 32#64,33⟩ : Region).Valid ∧ ∀ p, (⟨enrBase initial + 32#64,33⟩ : Region).Contains p → (enrInput initial).Contains p := by
    simpa [enrInput] using sourcePart
  have dst : (⟨ready.regs.r12 + 32#64,33⟩ : Region).Valid ∧ ∀ p, (⟨ready.regs.r12 + 32#64,33⟩ : Region).Contains p → (tableLoan initial).Contains p := by
    refine ⟨?_, ?_⟩
    · simpa using destPart.1
    · intro p hp; exact slot.2 p (destPart.2 p (by simpa using hp))
  refine ⟨?_, regs.2.2.2.2.2.2, regs.2.2.2.2.2.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [regs.2.2.2.2.1]; exact copy2_image entry facts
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
  · rw [copy2_return]; exact retPermit.2
  · rw [ce, copy2_return]; exact copy2_return_outside entry
  · rw [copy2_return]; exact retPermit.1
  · rw [ce]; intro p hp; exact (entry.codeGrant _ codeMember p hp).1
  · rw [se]; intro p hp; exact (entry.readGrant _ enrMember p (src.2 p hp)).1
  · rw [re]; intro p hp; exact (entry.readGrant _ stackMember p (returnPart.2 p hp)).1
  · rw [de]; intro p hp; exact (entry.writeGrant _ tableMember p (dst.2 p hp)).1

theorem copy2_completed {g : Grants} {initial ready out : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready out) :
    ∃ (result : Cpu) (trace : List Discv5.Copy.X86_64.Observation) (events : List Access),
      Discv5.Copy.X86_64.Completed (copy2Call initial out) result trace ∧
      Replay initial.rip (continuation initial) (copy2Call initial out) events result ∧
      events.length = 37 ∧ result.rip = sitePC initial.rip ⟨96, by decide⟩ ∧ result.ms = none ∧
      result.regs.rsp = initial.regs.rsp - 88#64 ∧
      Discv5.Copy.X86_64.readBytes result.mem (ready.regs.r12 + 32#64) 33 =
        Discv5.Copy.reference (Discv5.Copy.X86_64.readBytes (copy2Call initial out).mem (enrBase initial + 32#64) 33) := by
  have ce := copy2_entry entry zeroFacts facts
  have regs := copy2_registers facts
  obtain ⟨result, trace, complete, live, count⟩ := (X86_64.discv5_copy.equal.termination (copyAuthority g) _ ce).1
  have abi := X86_64.discv5_copy.equal.abi (copyAuthority g) _ _ _ ce complete
  have reference := X86_64.discv5_copy.equal.reference (copyAuthority g) _ _ _ ce complete
  have run := complete.1
  rw [regs.2.2.2.2.1] at run
  obtain ⟨events, lifted, length⟩ := inline_copy entry run
  have size : events.length = 37 := by rw [length, count, regs.2.2.1]; decide +kernel
  have sp : result.regs.rsp = initial.regs.rsp - 88#64 := by rw [abi.2.1, regs.2.2.2.1]; bv_decide
  refine ⟨result, trace, events, complete, lifted, size, abi.2.2.trans (copy2_return initial out), live, sp, ?_⟩
  simpa [regs.1, regs.2.1, regs.2.2.1] using reference.1

theorem copy2_return_cursor {g : Grants} {initial ready out result : Cpu} (entry : Entry g initial enr)
    (zeroFacts : ZeroReady initial ready) (facts : Copy2Ready initial ready out)
    {trace : List Discv5.Copy.X86_64.Observation}
    (complete : Discv5.Copy.X86_64.Completed (copy2Call initial out) result trace)
    (live : result.ms = none) : Cursor initial ⟨96, by decide⟩ result := by
  have ce := copy2_entry entry zeroFacts facts
  have regs := copy2_registers facts
  refine ⟨complete.2.trans (copy2_return initial out), live, ?_⟩
  change memoryImage initial.rip result.mem = Image.x86_64
  rw [← entry.ownImage]
  unfold memoryImage
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  have member : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have pos := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (List.mem_range.mp hi)
  have slot := zero_slot_region entry zeroFacts
  have outside : ¬(Discv5.Copy.X86_64.destination (copy2Call initial out)).Contains
      (initial.rip + BitVec.ofNat 64 i) := by
    intro hit
    apply entry.portableSeparate (tableLoan initial) (by simp) (callerCode initial)
      (List.mem_append_right _ member) _ _ pos
    apply slot.2
    have dest := forward_slice (⟨ready.regs.r12,448⟩ : Region) slot.1 32 33 (by omega) (by change 32+33 ≤ 448; omega)
    apply dest.2
    simpa [Discv5.Copy.X86_64.destination, regs.1, regs.2.2.1] using hit
  rw [(X86_64.discv5_copy.equal.memorySafety (copyAuthority g) _ _ _ ce complete).2 _ outside]
  apply copy2_mem_frame entry facts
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
