import Proofs.Discv5NodeAddX86_64CountReference

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline Discv5.NodeAdd
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

theorem count_return_cursor {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)

    (counted : Cpu) (pc : counted.rip = sitePC initial.rip ⟨58, by decide⟩)
    (live : counted.ms = none) (mem : counted.mem = (countCallState initial last).mem) :
    Cursor initial ⟨58, by decide⟩ counted := by
  refine ⟨pc, live, ?_⟩
  change memoryImage initial.rip counted.mem = Image.x86_64
  rw [mem, ← entry.ownImage]
  unfold memoryImage
  apply List.map_congr_left
  intro i inRange
  apply congrArg UInt8.ofBitVec
  apply count_mem_outside entry run equalDone done bucketDone accepted fitsDone
  intro inStack
  have member : callerCode initial ∈ codeRegions initial := by simp [codeRegions]
  have ne : callerCode initial ≠ stack initial := by
    intro eq; have h := congrArg Region.size eq; change 449 = 192 at h; omega
  exact entry.stackSeparate (callerCode initial) (List.mem_append_right _ member) ne _ inStack
    (Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (List.mem_range.mp inRange))

theorem count_return_registers {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)


    {counted : Cpu} {ct : List Discv5.Model.NodeCount.X86_64.Observation}
    (complete : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState initial last) counted ct) :
    counted.regs.r15 = scratchBase initial ∧ counted.regs.r13 = result.regs.rax ∧
      counted.regs.rbx = enrBase initial ∧ counted.regs.rbp = recordBase initial ∧
      counted.flags.df = false := by
  have abi := X86_64.discv5_node_count.equal.abi (countAuthority g) _ _ _
    (count_entry entry run equalDone done bucketDone accepted fitsDone) complete
  have regs := fits_return_registers entry run equalDone done bucketDone accepted fitsDone
  have preserved := abi.2.1
  have r15 := congrArg (fun c : Cpu => c.regs.r15) preserved
  have r13 := congrArg (fun c : Cpu => c.regs.r13) preserved
  have rbx := congrArg (fun c : Cpu => c.regs.rbx) preserved
  have rbp := congrArg (fun c : Cpu => c.regs.rbp) preserved
  have df := congrArg (fun c : Cpu => c.flags.df) preserved
  have entryDF := (count_entry entry run equalDone done bucketDone accepted fitsDone).directionClear
  simp [Discv5.Model.NodeCount.X86_64.protectedState, Discv5.Model.NodeCount.X86_64.keptRegs,
    countCallState, countArg3, countArg2, countArg1, admittedState, fitsResultTest,
    testRegister, movePC, Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Value.writeView_q, regs] at r15 r13 rbx rbp
  change counted.flags.df = (countCallState initial last).flags.df at df
  exact ⟨r15, r13, rbx, rbp, df.trans entryDF⟩

def countSaved (initial counted : Cpu) :=
  movePC counted .r12 counted.regs.rdx (sitePC initial.rip ⟨59, by decide⟩)

def countCompared (initial counted : Cpu) : Cpu :=
  {(countSaved initial counted) with
    flags := Flags.sub .q (countSaved initial counted).regs.rax 16 (countSaved initial counted).flags,
    rip := sitePC initial.rip ⟨60, by decide⟩}

theorem Cursor.countCompare {g : Grants} {initial counted : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨58, by decide⟩ counted) :
    ∃ path, Replay initial.rip (continuation initial) counted path (countCompared initial counted) ∧
      Cursor initial ⟨60, by decide⟩ (countCompared initial counted) ∧
      (countCompared initial counted).flags.cf = decide (counted.regs.rax.toNat < 16) ∧ path.length = 2 := by
  obtain ⟨move, saved⟩ := start.moveAt (j := ⟨59, by decide⟩) entry .r12 .rdx 3
    (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨59, by decide⟩ (countSaved initial counted) at saved
  have effect : step (instructionAt ⟨59, by decide⟩) (countSaved initial counted) = countCompared initial counted := by
    change step ⟨.bin .cmp .q (.reg .rax) (.imm 16), 4⟩ _ = _
    rw [step_cmp_reg_imm .q .rax 16 saved.live, saved.pc, site_add _ ⟨59, by decide⟩ ⟨60, by decide⟩ 4#64 (by decide +kernel)]
    simp [countCompared, Cpu.setFlags, Cpu.setRip, Cpu.getReg, Regs.get, Value.trunc_q]
  have obs : observe (countSaved initial counted) (instructionAt ⟨59, by decide⟩) = event initial.rip ⟨59, by decide⟩ := by
    change (⟨(countSaved initial counted).rip, 4, none, none⟩ : Access) = _
    unfold event
    rw [saved.pc]
    rfl
  have path := saved.instruction entry effect obs
  have cursor : Cursor initial ⟨60, by decide⟩ (countCompared initial counted) := ⟨rfl, saved.live, saved.image⟩
  refine ⟨_, move.append path, cursor, ?_, by simp⟩
  have mask (x : Val) : x &&& Size.mask .q = x := BitVec.and_allOnes
  simp [countCompared, countSaved, movePC, Cpu.setReg, Cpu.setRip, Regs.set, Flags.sub, Flags.subCF, Value.uval, Value.trunc, mask]

theorem Cursor.countDecision {g : Grants} {initial counted : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨58, by decide⟩ counted) :
    if counted.regs.rax.toNat < 16 then
      ∃ path, Replay initial.rip (continuation initial) counted path
        ((countCompared initial counted).setRip (sitePC initial.rip ⟨61, by decide⟩)) ∧
        Cursor initial ⟨61, by decide⟩ ((countCompared initial counted).setRip (sitePC initial.rip ⟨61, by decide⟩)) ∧ path.length = 3
    else
      ∃ path, Replay initial.rip (continuation initial) counted path
        ((countCompared initial counted).setRip (sitePC initial.rip ⟨63, by decide⟩)) ∧
        Cursor initial ⟨63, by decide⟩ ((countCompared initial counted).setRip (sitePC initial.rip ⟨63, by decide⟩)) ∧ path.length = 3 := by
  obtain ⟨events, prior, compare, flag, count⟩ := start.countCompare entry
  by_cases small : counted.regs.rax.toNat < 16
  · simp only [small, if_pos]
    have edge := compare.branchAt (j := ⟨61, by decide⟩) entry .ae 8 false 2 (by decide +kernel)
      (by simp [Cc.eval, flag, small]) (by decide +kernel)
    exact ⟨_, prior.append edge.1, edge.2, by simp [count]⟩
  · simp only [small, if_false]
    have edge := compare.branchAt (j := ⟨63, by decide⟩) entry .ae 8 true 2 (by decide +kernel)
      (by simp [Cc.eval, flag, small]) (by decide +kernel)
    exact ⟨_, prior.append edge.1, edge.2, by simp [count]⟩

def fullBucketState (initial counted : Cpu) :=
  (countCompared initial counted).setRip (sitePC initial.rip ⟨63, by decide⟩)
def countSecondArg1 (initial counted : Cpu) := movePC (fullBucketState initial counted) .rdi (fullBucketState initial counted).regs.r15 (sitePC initial.rip ⟨64, by decide⟩)
def countSecondArg2 (initial counted : Cpu) := movePC (countSecondArg1 initial counted) .rsi (countSecondArg1 initial counted).regs.r13 (sitePC initial.rip ⟨65, by decide⟩)
def countSecondArg3 (initial counted : Cpu) := movePC (countSecondArg2 initial counted) .rdx (Value.trunc .d 2) (sitePC initial.rip ⟨66, by decide⟩)

theorem Cursor.countSecondPrepare {g : Grants} {initial counted : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨58, by decide⟩ counted) (full : ¬counted.regs.rax.toNat < 16) :
    ∃ path, Replay initial.rip (continuation initial) counted path (countSecondArg3 initial counted) ∧
      Cursor initial ⟨66, by decide⟩ (countSecondArg3 initial counted) ∧ path.length = 6 := by
  have branch := start.countDecision entry
  simp only [full, if_false] at branch
  obtain ⟨prior, path, cursor, count⟩ := branch
  change Cursor initial ⟨63, by decide⟩ (fullBucketState initial counted) at cursor
  obtain ⟨a, ac⟩ := cursor.moveAt (j := ⟨64, by decide⟩) entry .rdi .r15 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨64, by decide⟩ (countSecondArg1 initial counted) at ac
  obtain ⟨b, bc⟩ := ac.moveAt (j := ⟨65, by decide⟩) entry .rsi .r13 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨65, by decide⟩ (countSecondArg2 initial counted) at bc
  obtain ⟨c, cc⟩ := bc.immAt (j := ⟨66, by decide⟩) entry .rdx 2 5 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨66, by decide⟩ (countSecondArg3 initial counted) at cc
  exact ⟨_, ((path.append a).append b).append c, cc, by simp [count]⟩

def countSecondCallState (initial counted : Cpu) : Cpu :=
  ((countSecondArg3 initial counted).push .q (sitePC initial.rip ⟨67, by decide⟩)).setRip (childPC initial.rip .count)

theorem count_second_target (base : Val) :
    sitePC base ⟨66, by decide⟩ + 5#64 + (-945 : Val) = childPC base .count := by
  simp [sitePC, offsets, childPC, childOffset, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem Cursor.nativeSecondCountCall {g : Grants} {initial counted : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨66, by decide⟩ (countSecondArg3 initial counted)) :
    Replay initial.rip (continuation initial) (countSecondArg3 initial counted)
      [observe (countSecondArg3 initial counted) (instructionAt ⟨66, by decide⟩)] (countSecondCallState initial counted) := by
  let i : Site := ⟨66, by decide⟩
  have codeMember : childCode initial .count ∈ codeRegions initial := by simp [codeRegions]
  have position : (childCode initial .count).Contains (childPC initial.rip .count) := by
    have pos := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ codeMember) (show 0 < childExtent .count by decide +kernel)
    simpa [childCode] using pos
  have targetCanonical : canonical (childPC initial.rip .count) = true := (entry.codeGrant _ codeMember _ position).2
  have effect : step (instructionAt i) (countSecondArg3 initial counted) = countSecondCallState initial counted := by
    change step ⟨.call (.rel (-945)), 5⟩ (countSecondArg3 initial counted) = _
    have can : canonical ((countSecondArg3 initial counted).rip + 5#64 + (-945 : Val)) = true := by
      rw [start.pc, count_second_target]; exact targetCanonical
    rw [Discv5.Bucket.X86_64.call_effect _ _ start.live can, start.pc, count_second_target]
    have next : sitePC initial.rip ⟨66, by decide⟩ + 5#64 = sitePC initial.rip ⟨67, by decide⟩ := by
      apply site_add; decide +kernel
    rw [next]; rfl
  exact start.instruction entry effect rfl

end Discv5.NodeAdd.X86_64
