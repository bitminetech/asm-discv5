import Proofs.Discv5NodeAddX86_64CountSecondReference

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

theorem count_second_return_cursor {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)

    {first : Cpu} (firstSp : first.regs.rsp = initial.regs.rsp - 88#64)
    (firstMem : first.mem = (countCallState initial last).mem)
    (counted : Cpu) (pc : counted.rip = sitePC initial.rip ⟨67, by decide⟩)
    (live : counted.ms = none) (mem : counted.mem = (countSecondCallState initial first).mem) :
    Cursor initial ⟨67, by decide⟩ counted := by
  refine ⟨pc, live, ?_⟩
  change memoryImage initial.rip counted.mem = Image.x86_64
  rw [mem, ← entry.ownImage]
  unfold memoryImage
  apply List.map_congr_left
  intro i inRange
  apply congrArg UInt8.ofBitVec
  apply count_second_mem_outside entry run equalDone done bucketDone accepted fitsDone firstSp firstMem
  intro inStack
  have member : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have ne : callerCode initial ≠ stack initial := by
    intro eq; have h := congrArg Region.size eq; change 449 = 192 at h; omega
  exact entry.stackSeparate (callerCode initial) (List.mem_append_right _ member) ne _ inStack
    (Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (List.mem_range.mp inRange))

def secondCountSaved (initial counted : Cpu) :=
  movePC counted .r12 counted.regs.rdx (sitePC initial.rip ⟨68, by decide⟩)

def secondCountCompared (initial counted : Cpu) : Cpu :=
  {(secondCountSaved initial counted) with
    flags := Flags.sub .q (secondCountSaved initial counted).regs.rax 10 (secondCountSaved initial counted).flags,
    rip := sitePC initial.rip ⟨69, by decide⟩}

theorem Cursor.secondCountCompare {g : Grants} {initial counted : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨67, by decide⟩ counted) :
    ∃ path, Replay initial.rip (continuation initial) counted path (secondCountCompared initial counted) ∧
      Cursor initial ⟨69, by decide⟩ (secondCountCompared initial counted) ∧
      (secondCountCompared initial counted).flags.cf = decide (counted.regs.rax.toNat < 10) ∧ path.length = 2 := by
  obtain ⟨move, saved⟩ := start.moveAt (j := ⟨68, by decide⟩) entry .r12 .rdx 3
    (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨68, by decide⟩ (secondCountSaved initial counted) at saved
  have effect : step (instructionAt ⟨68, by decide⟩) (secondCountSaved initial counted) = secondCountCompared initial counted := by
    change step ⟨.bin .cmp .q (.reg .rax) (.imm 10), 4⟩ _ = _
    rw [step_cmp_reg_imm .q .rax 10 saved.live, saved.pc, site_add _ ⟨68, by decide⟩ ⟨69, by decide⟩ 4#64 (by decide +kernel)]
    simp [secondCountCompared, Cpu.setFlags, Cpu.setRip, Cpu.getReg, Regs.get, Value.trunc_q]
  have obs : observe (secondCountSaved initial counted) (instructionAt ⟨68, by decide⟩) = event initial.rip ⟨68, by decide⟩ := by
    change (⟨(secondCountSaved initial counted).rip, 4, none, none⟩ : Access) = _
    unfold event
    rw [saved.pc]
    rfl
  have path := saved.instruction entry effect obs
  have cursor : Cursor initial ⟨69, by decide⟩ (secondCountCompared initial counted) := ⟨rfl, saved.live, saved.image⟩
  refine ⟨_, move.append path, cursor, ?_, by simp⟩
  have mask (x : Val) : x &&& Size.mask .q = x := BitVec.and_allOnes
  simp [secondCountCompared, secondCountSaved, movePC, Cpu.setReg, Cpu.setRip, Regs.set, Flags.sub, Flags.subCF, Value.uval, Value.trunc, mask]

theorem Cursor.secondCountDecision {g : Grants} {initial counted : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨67, by decide⟩ counted) :
    if counted.regs.rax.toNat < 10 then
      ∃ path, Replay initial.rip (continuation initial) counted path
        ((secondCountCompared initial counted).setRip (sitePC initial.rip ⟨71, by decide⟩)) ∧
        Cursor initial ⟨71, by decide⟩ ((secondCountCompared initial counted).setRip (sitePC initial.rip ⟨71, by decide⟩)) ∧ path.length = 3
    else
      ∃ path, Replay initial.rip (continuation initial) counted path
        ((secondCountCompared initial counted).setRip (sitePC initial.rip ⟨70, by decide⟩)) ∧
        Cursor initial ⟨70, by decide⟩ ((secondCountCompared initial counted).setRip (sitePC initial.rip ⟨70, by decide⟩)) ∧ path.length = 3 := by
  obtain ⟨events, prior, compare, flag, count⟩ := start.secondCountCompare entry
  by_cases small : counted.regs.rax.toNat < 10
  · simp only [small, if_pos]
    have edge := compare.branchAt (j := ⟨71, by decide⟩) entry .b 3 true 2 (by decide +kernel)
      (by simp [Cc.eval, flag, small]) (by decide +kernel)
    exact ⟨_, prior.append edge.1, edge.2, by simp [count]⟩
  · simp only [small, if_false]
    have edge := compare.branchAt (j := ⟨70, by decide⟩) entry .b 3 false 2 (by decide +kernel)
      (by simp [Cc.eval, flag, small]) (by decide +kernel)
    exact ⟨_, prior.append edge.1, edge.2, by simp [count]⟩

def replacementChoice (initial counted : Cpu) : Cpu :=
  if counted.regs.rax.toNat < 10 then
    (secondCountCompared initial counted).setRip (sitePC initial.rip ⟨71, by decide⟩)
  else
    movePC ((secondCountCompared initial counted).setRip (sitePC initial.rip ⟨70, by decide⟩))
      .r12 counted.regs.rcx (sitePC initial.rip ⟨71, by decide⟩)

theorem Cursor.replacementChoice {g : Grants} {initial counted : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨67, by decide⟩ counted) :
    ∃ path, Replay initial.rip (continuation initial) counted path (replacementChoice initial counted) ∧
      Cursor initial ⟨71, by decide⟩ (replacementChoice initial counted) ∧
      (replacementChoice initial counted).regs.r12 =
        (if counted.regs.rax.toNat < 10 then counted.regs.rdx else counted.regs.rcx) ∧ path.length ≤ 4 := by
  have branch := start.secondCountDecision entry
  by_cases small : counted.regs.rax.toNat < 10
  · simp only [small, if_pos] at branch ⊢
    obtain ⟨path, run, cursor, count⟩ := branch
    refine ⟨path, ?_, ?_, ?_, by omega⟩
    · simpa [Discv5.NodeAdd.X86_64.replacementChoice, small] using run
    · simpa [Discv5.NodeAdd.X86_64.replacementChoice, small] using cursor
    · simp [Discv5.NodeAdd.X86_64.replacementChoice, small, secondCountCompared, secondCountSaved, movePC, Cpu.setReg,
        Cpu.setRip, Regs.set, Value.writeView_q]
  · simp only [small, if_false] at branch ⊢
    obtain ⟨path, run, cursor, count⟩ := branch
    obtain ⟨step, next⟩ := cursor.moveAt (j := ⟨71, by decide⟩) entry .r12 .rcx 3
      (by decide +kernel) (by decide +kernel)
    have rcx : ((secondCountCompared initial counted).setRip (sitePC initial.rip ⟨70, by decide⟩)).regs.get .rcx = counted.regs.rcx := by
      simp [secondCountCompared, secondCountSaved, movePC, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.writeView_q]
    rw [rcx] at step next
    refine ⟨path ++ [event initial.rip ⟨70, by decide⟩], ?_, ?_, ?_, by simp [count]⟩
    · simpa [Discv5.NodeAdd.X86_64.replacementChoice, small] using run.append step
    · simpa [Discv5.NodeAdd.X86_64.replacementChoice, small] using next
    · simp [Discv5.NodeAdd.X86_64.replacementChoice, small, movePC, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView_q]

def replacementReady (initial counted : Cpu) :=
  movePC (replacementChoice initial counted) .r14 (Value.trunc .d 2) (sitePC initial.rip ⟨72, by decide⟩)

theorem Cursor.replacementReady {g : Grants} {initial counted : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨67, by decide⟩ counted) :
    ∃ path, Replay initial.rip (continuation initial) counted path (replacementReady initial counted) ∧
      Cursor initial ⟨72, by decide⟩ (replacementReady initial counted) ∧
      (replacementReady initial counted).regs.r12 =
        (if counted.regs.rax.toNat < 10 then counted.regs.rdx else counted.regs.rcx) ∧
      (replacementReady initial counted).regs.r14 = 2#64 ∧ path.length ≤ 5 := by
  obtain ⟨events, prior, cursor, slot, count⟩ := start.replacementChoice entry
  obtain ⟨step, next⟩ := cursor.immAt (j := ⟨72, by decide⟩) entry .r14 2 6
    (by decide +kernel) (by decide +kernel)
  refine ⟨events ++ [event initial.rip ⟨71, by decide⟩], ?_, ?_, ?_, ?_, by simp; omega⟩
  · exact prior.append step
  · exact next
  · simpa [Discv5.NodeAdd.X86_64.replacementReady, movePC, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView_q] using slot
  · simp [Discv5.NodeAdd.X86_64.replacementReady, movePC, Cpu.setReg, Cpu.setRip, Regs.set, Value.writeView_q, Value.trunc, Size.mask]

theorem Cursor.jumpAt {g : Grants} {initial s : Cpu} {i j : Site} (entry : Entry g initial enr)
    (start : Cursor initial i s) (disp : Address) (op : instructionAt i = ⟨.jmp (.rel disp), 2⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + (2#64 + disp) = BitVec.ofNat 64 offsets[j.val]!) :
    let t := s.setRip (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  have effect : step (instructionAt i) s = s.setRip (sitePC initial.rip j) := by
    have eq : s.rip + BitVec.ofNat 64 2 + disp = sitePC initial.rip j := by
      rw [start.pc, BitVec.add_assoc, site_add _ i j _ next]
    rw [op, step_jmp_rel disp start.live (by rw [eq]; exact site_canonical entry j), eq]
    rfl
  have obs : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, 2, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect obs, ⟨rfl, start.live, start.image⟩⟩

def availableFirst (initial counted : Cpu) :=
  (countCompared initial counted).setRip (sitePC initial.rip ⟨61, by decide⟩)
def firstTyped (initial counted : Cpu) :=
  movePC (availableFirst initial counted) .r14 (Value.trunc .d 1) (sitePC initial.rip ⟨62, by decide⟩)
def firstReady (initial counted : Cpu) := (firstTyped initial counted).setRip (sitePC initial.rip ⟨72, by decide⟩)

theorem Cursor.firstReady {g : Grants} {initial counted : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨58, by decide⟩ counted) (small : counted.regs.rax.toNat < 16) :
    ∃ path, Replay initial.rip (continuation initial) counted path (firstReady initial counted) ∧
      Cursor initial ⟨72, by decide⟩ (firstReady initial counted) ∧
      (firstReady initial counted).regs.r12 = counted.regs.rdx ∧
      (firstReady initial counted).regs.r14 = 1#64 ∧ path.length = 5 := by
  have branch := start.countDecision entry
  simp only [small, if_pos] at branch
  obtain ⟨events, prior, cursor, count⟩ := branch
  change Cursor initial ⟨61, by decide⟩ (availableFirst initial counted) at cursor
  obtain ⟨setType, typed⟩ := cursor.immAt (j := ⟨62, by decide⟩) entry .r14 1 6
    (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨62, by decide⟩ (firstTyped initial counted) at typed
  obtain ⟨jump, ready⟩ := typed.jumpAt (j := ⟨72, by decide⟩) entry 34 (by decide +kernel) (by decide +kernel)
  refine ⟨_, (prior.append setType).append jump, ready, ?_, ?_, by simp [count]⟩
  · simp [Discv5.NodeAdd.X86_64.firstReady, firstTyped, availableFirst, countCompared, countSaved,
      movePC, Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView_q]
  · simp [Discv5.NodeAdd.X86_64.firstReady, firstTyped, availableFirst, movePC, Cpu.setRip, Cpu.setReg,
      Regs.set, Value.writeView_q, Value.trunc, Size.mask]

def slotZeroed (initial ready : Cpu) := zeroRegister ready .rax (sitePC initial.rip ⟨73, by decide⟩)
def slotTested (initial ready : Cpu) := testRegister (slotZeroed initial ready) .r12 (sitePC initial.rip ⟨74, by decide⟩)

theorem Cursor.slotTest {g : Grants} {initial ready : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨72, by decide⟩ ready) :
    ∃ path, Replay initial.rip (continuation initial) ready path (slotTested initial ready) ∧
      Cursor initial ⟨74, by decide⟩ (slotTested initial ready) ∧
      (slotTested initial ready).flags.zf = (ready.regs.r12 == 0#64) ∧
      (slotTested initial ready).regs.rax = 0#64 ∧
      (slotTested initial ready).regs.r12 = ready.regs.r12 ∧ path.length = 2 := by
  obtain ⟨a, ac⟩ := start.zeroAt (j := ⟨73, by decide⟩) entry .rax 2 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨73, by decide⟩ (slotZeroed initial ready) at ac
  obtain ⟨b, bc, flag⟩ := ac.testRegisterAt (j := ⟨74, by decide⟩) entry .r12 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨74, by decide⟩ (slotTested initial ready) at bc
  refine ⟨_, a.append b, bc, ?_, ?_, ?_, by simp⟩
  · simpa [slotTested, slotZeroed, testRegister, zeroRegister, Regs.get, Regs.set] using flag
  · simp [slotTested, slotZeroed, testRegister, zeroRegister, Regs.get, Regs.set]
  · simp [slotTested, slotZeroed, testRegister, zeroRegister, Regs.get, Regs.set]

theorem Cursor.slotDecision {g : Grants} {initial ready : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨72, by decide⟩ ready) :
    if ready.regs.r12 = 0#64 then
      ∃ path, Replay initial.rip (continuation initial) ready path
        ((slotTested initial ready).setRip (sitePC initial.rip ⟨109, by decide⟩)) ∧
        Cursor initial ⟨109, by decide⟩ ((slotTested initial ready).setRip (sitePC initial.rip ⟨109, by decide⟩)) ∧ path.length = 3
    else
      ∃ path, Replay initial.rip (continuation initial) ready path
        ((slotTested initial ready).setRip (sitePC initial.rip ⟨75, by decide⟩)) ∧
        Cursor initial ⟨75, by decide⟩ ((slotTested initial ready).setRip (sitePC initial.rip ⟨75, by decide⟩)) ∧ path.length = 3 := by
  obtain ⟨events, prior, cursor, flag, _, _, count⟩ := start.slotTest entry
  by_cases zero : ready.regs.r12 = 0#64
  · simp only [zero, if_pos]
    have edge := cursor.branchAt (j := ⟨109, by decide⟩) entry .e 164 true 6 (by decide +kernel)
      (by change (slotTested initial ready).flags.zf = true; rw [flag]; simp [zero]) (by decide +kernel)
    exact ⟨_, prior.append edge.1, edge.2, by simp [count]⟩
  · simp only [zero, if_false]
    have edge := cursor.branchAt (j := ⟨75, by decide⟩) entry .e 164 false 6 (by decide +kernel)
      (by change (slotTested initial ready).flags.zf = false; rw [flag]; simp [zero]) (by decide +kernel)
    exact ⟨_, prior.append edge.1, edge.2, by simp [count]⟩

def selectedSlotState (initial ready : Cpu) :=
  (slotTested initial ready).setRip (sitePC initial.rip ⟨75, by decide⟩)
def zeroArg1 (initial ready : Cpu) := movePC (selectedSlotState initial ready) .rdi (selectedSlotState initial ready).regs.r12 (sitePC initial.rip ⟨76, by decide⟩)
def zeroArg2 (initial ready : Cpu) := movePC (zeroArg1 initial ready) .rsi (Value.trunc .d 448) (sitePC initial.rip ⟨77, by decide⟩)

theorem Cursor.zeroPrepare {g : Grants} {initial ready : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨72, by decide⟩ ready) (nonzero : ready.regs.r12 ≠ 0#64) :
    ∃ path, Replay initial.rip (continuation initial) ready path (zeroArg2 initial ready) ∧
      Cursor initial ⟨77, by decide⟩ (zeroArg2 initial ready) ∧
      (zeroArg2 initial ready).regs.rdi = ready.regs.r12 ∧ (zeroArg2 initial ready).regs.rsi = 448#64 ∧ path.length = 5 := by
  have branch := start.slotDecision entry
  simp only [nonzero, if_false] at branch
  obtain ⟨events, prior, cursor, count⟩ := branch
  change Cursor initial ⟨75, by decide⟩ (selectedSlotState initial ready) at cursor
  obtain ⟨a, ac⟩ := cursor.moveAt (j := ⟨76, by decide⟩) entry .rdi .r12 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨76, by decide⟩ (zeroArg1 initial ready) at ac
  obtain ⟨b, bc⟩ := ac.immAt (j := ⟨77, by decide⟩) entry .rsi 448 5 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨77, by decide⟩ (zeroArg2 initial ready) at bc
  refine ⟨_, (prior.append a).append b, bc, ?_, ?_, by simp [count]⟩
  · simp [zeroArg2, zeroArg1, selectedSlotState, slotTested, slotZeroed, testRegister, zeroRegister,
      movePC, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView_q]
  · simp [zeroArg2, movePC, Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView_q, Value.trunc, Size.mask]

def zeroCallState (initial ready : Cpu) :=
  ((zeroArg2 initial ready).push .q (sitePC initial.rip ⟨78, by decide⟩)).setRip (childPC initial.rip .zero)

theorem zero_target (base : Val) :
    sitePC base ⟨77, by decide⟩ + 5#64 + (-8811 : Val) = childPC base .zero := by
  simp [sitePC, offsets, childPC, childOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem Cursor.nativeZeroCall {g : Grants} {initial ready : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨77, by decide⟩ (zeroArg2 initial ready)) :
    Replay initial.rip (continuation initial) (zeroArg2 initial ready)
      [observe (zeroArg2 initial ready) (instructionAt ⟨77, by decide⟩)] (zeroCallState initial ready) := by
  let i : Site := ⟨77, by decide⟩
  have member : childCode initial .zero ∈ codeRegions initial := by simp [codeRegions]
  have position : (childCode initial .zero).Contains (childPC initial.rip .zero) := by
    have pos := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (show 0 < childExtent .zero by decide +kernel)
    simpa [childCode] using pos
  have targetCanonical : canonical (childPC initial.rip .zero) = true := (entry.codeGrant _ member _ position).2
  have effect : step (instructionAt i) (zeroArg2 initial ready) = zeroCallState initial ready := by
    change step ⟨.call (.rel (-8811)), 5⟩ (zeroArg2 initial ready) = _
    have can : canonical ((zeroArg2 initial ready).rip + 5#64 + (-8811 : Val)) = true := by
      rw [start.pc, zero_target]; exact targetCanonical
    rw [Discv5.Bucket.X86_64.call_effect _ _ start.live can, start.pc, zero_target]
    have next : sitePC initial.rip ⟨77, by decide⟩ + 5#64 = sitePC initial.rip ⟨78, by decide⟩ := by
      apply site_add; decide +kernel
    rw [next]; rfl
  exact start.instruction entry effect rfl

end Discv5.NodeAdd.X86_64
