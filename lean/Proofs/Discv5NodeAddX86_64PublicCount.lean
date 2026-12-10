import Proofs.Discv5NodeAddX86_64PublicInstall

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def countPrelude (s : Cpu) : List Access :=
  [event s.rip ⟨52, by decide⟩, event s.rip ⟨53, by decide⟩, event s.rip ⟨54, by decide⟩,
    event s.rip ⟨55, by decide⟩, event s.rip ⟨56, by decide⟩,
    ⟨sitePC s.rip ⟨57, by decide⟩,5,none,some (s.regs.rsp-96#64,8)⟩]

theorem count_prelude {g : Grants} {initial child final found result last : Cpu} {sites : List (Fin 14)}
    {events : List Discv5.NodeFind.X86_64.Access} {trace : List Discv5.Bucket.X86_64.Access} {fs : List Discv5.IPFits.X86_64.Access}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (equalDone : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (done : Discv5.NodeFind.X86_64.Completed (findCallState initial final) found events)
    (bucketDone : Discv5.Bucket.X86_64.Completed (bucketCallState initial found) result trace)
    (accepted : (Discv5.ENREndpoint.reference (Discv5.ENREndpoint.X86_64.fields initial.mem (enrBase initial))).1 ≠ 0#64)
    (fitsDone : Discv5.IPFits.X86_64.Completed (fitsCallState initial result) last fs)
    (admitted : last.regs.rax ≠ 0#64) :
    Replay initial.rip (continuation initial) last (countPrelude initial) (countCallState initial last) := by
  have ⟨test, _, _⟩ := fits_result_test entry run equalDone done bucketDone accepted fitsDone
  have branch := fits_decision entry run equalDone done bucketDone accepted fitsDone
  simp only [admitted, if_false] at branch
  have start := branch.2
  change Cursor initial ⟨54, by decide⟩ (admittedState initial last) at start
  obtain ⟨a, ac⟩ := start.moveAt (j := ⟨55, by decide⟩) entry .rdi .r15 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨55, by decide⟩ (countArg1 initial last) at ac
  obtain ⟨b, bc⟩ := ac.moveAt (j := ⟨56, by decide⟩) entry .rsi .r13 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨56, by decide⟩ (countArg2 initial last) at bc
  obtain ⟨c, cc⟩ := bc.immAt (j := ⟨57, by decide⟩) entry .rdx 1 5 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨57, by decide⟩ (countArg3 initial last) at cc
  have call := native_count_call entry run equalDone done bucketDone accepted fitsDone admitted
  have access : observe (countArg3 initial last) (instructionAt ⟨57, by decide⟩) =
      ⟨sitePC initial.rip ⟨57, by decide⟩,5,none,some (initial.regs.rsp-96#64,8)⟩ := by
    change (⟨(countArg3 initial last).rip,5,none,some ((countCallState initial last).regs.rsp,8)⟩ : Access) = _
    rw [cc.pc, (count_call_registers entry run equalDone done bucketDone accepted fitsDone).2.2.2.1]
  rw [access] at call
  exact ((((test.append branch.1).append a).append b).append c).append call

theorem public_count_child {ga gb : Grants} {a b ua ub ta tb fa fb ra rb la lb : Cpu}
    {left right : EthLib.Networking.Enr.Enr} {sa sb : List (Fin 14)}
    {ea eb : List Discv5.NodeFind.X86_64.Access} {ba bb : List Discv5.Bucket.X86_64.Access}
    {ia ib : List Discv5.IPFits.X86_64.Access}
    (entryA : Entry ga a left) (entryB : Entry gb b right) (same : PublicEq a b left right)
    (runA : Discv5.ENREndpoint.X86_64.Run (endpointCallState a) ua)
    (runB : Discv5.ENREndpoint.X86_64.Run (endpointCallState b) ub)
    (equalA : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState a ua) ta sa)
    (equalB : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState b ub) tb sb)
    (findA : Discv5.NodeFind.X86_64.Completed (findCallState a ta) fa ea)
    (findB : Discv5.NodeFind.X86_64.Completed (findCallState b tb) fb eb)
    (bucketA : Discv5.Bucket.X86_64.Completed (bucketCallState a fa) ra ba)
    (bucketB : Discv5.Bucket.X86_64.Completed (bucketCallState b fb) rb bb)
    (bucketEq : ra.regs.rax = rb.regs.rax)
    (acceptedA : (Discv5.ENREndpoint.reference (inputFields a)).1 ≠ 0#64)
    (acceptedB : (Discv5.ENREndpoint.reference (inputFields b)).1 ≠ 0#64)
    (fitsA : Discv5.IPFits.X86_64.Completed (fitsCallState a ra) la ia)
    (fitsB : Discv5.IPFits.X86_64.Completed (fitsCallState b rb) lb ib) :
    Discv5.Requirements.NodeCount.X86_64.PublicEq (countCallState a la) (countCallState b lb) := by
  have regsA := count_call_registers entryA runA equalA findA bucketA acceptedA fitsA
  have regsB := count_call_registers entryB runB equalB findB bucketB acceptedB fitsB
  have regionsA := count_regions entryA runA equalA findA bucketA acceptedA fitsA
  have regionsB := count_regions entryB runB equalB findB bucketB acceptedB fitsB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [regsA.2.2.2.2, regsB.2.2.2.2, same.pc]
  · simp only [Discv5.Requirements.NodeCount.X86_64.scratch, regsA.1, regsB.1, same.scratch]
  · have ta := congrArg Region.base regionsA.2.2.1
    have tb := congrArg Region.base regionsB.2.2.1
    change Discv5.Model.NodeCount.X86_64.tableBase (countCallState a la) = tableBase a at ta
    change Discv5.Model.NodeCount.X86_64.tableBase (countCallState b lb) = tableBase b at tb
    rw [ta, tb]
    simp only [tableBase, same.stateAddress]
  · simp only [Discv5.Requirements.NodeCount.X86_64.bucket, regsA.2.1, regsB.2.1, bucketEq]
  · simp only [Discv5.Requirements.NodeCount.X86_64.kind, regsA.2.2.1, regsB.2.2.1]
  · simp only [Discv5.Requirements.NodeCount.X86_64.stack, regsA.2.2.2.1, regsB.2.2.2.1, same.sp]
  · rw [count_call_return, count_call_return, same.pc]
  · intro i fit
    rw [count_slot entryA runA equalA findA bucketA acceptedA fitsA fit,
      count_slot entryB runB equalB findB bucketB acceptedB fitsB fit]
    have slot := same.slots i fit
    simp only [Discv5.NodeAdd.Slot.countView, slot.marker, slot.bucket, slot.added]

structure PublicCountResult (initial entered counted : Cpu) (resume : Site) (bucket kind : Val) : Prop where
  pc : counted.rip = sitePC initial.rip resume
  live : counted.ms = none
  sp : counted.regs.rsp = initial.regs.rsp - 88#64
  memory : counted.mem = entered.mem
  value : Discv5.Requirements.NodeCount.X86_64.returnValues counted = expectedCount initial bucket kind

theorem public_count_phase {ga gb : Grants} {a b ua ub ta tb fa fb ra rb la lb : Cpu}
    {left right : EthLib.Networking.Enr.Enr} {sa sb : List (Fin 14)}
    {ea eb : List Discv5.NodeFind.X86_64.Access} {ba bb : List Discv5.Bucket.X86_64.Access}
    {ia ib : List Discv5.IPFits.X86_64.Access}
    (entryA : Entry ga a left) (entryB : Entry gb b right) (same : PublicEq a b left right)
    (runA : Discv5.ENREndpoint.X86_64.Run (endpointCallState a) ua)
    (runB : Discv5.ENREndpoint.X86_64.Run (endpointCallState b) ub)
    (equalA : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState a ua) ta sa)
    (equalB : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState b ub) tb sb)
    (findA : Discv5.NodeFind.X86_64.Completed (findCallState a ta) fa ea)
    (findB : Discv5.NodeFind.X86_64.Completed (findCallState b tb) fb eb)
    (bucketA : Discv5.Bucket.X86_64.Completed (bucketCallState a fa) ra ba)
    (bucketB : Discv5.Bucket.X86_64.Completed (bucketCallState b fb) rb bb)
    (bucketEq : ra.regs.rax = rb.regs.rax)
    (acceptedA : (Discv5.ENREndpoint.reference (inputFields a)).1 ≠ 0#64)
    (acceptedB : (Discv5.ENREndpoint.reference (inputFields b)).1 ≠ 0#64)
    (fitsA : Discv5.IPFits.X86_64.Completed (fitsCallState a ra) la ia)
    (fitsB : Discv5.IPFits.X86_64.Completed (fitsCallState b rb) lb ib)
    (admittedA : la.regs.rax ≠ 0#64) (admittedB : lb.regs.rax ≠ 0#64) :
    ∃ ra' rb' ea eb events,
      Discv5.Requirements.NodeCount.X86_64.Completed (countCallState a la) ra' ea ∧
      Discv5.Requirements.NodeCount.X86_64.Completed (countCallState b lb) rb' eb ∧
      Replay a.rip (continuation a) la events ra' ∧ Replay b.rip (continuation b) lb events rb' ∧
      Discv5.Requirements.NodeCount.X86_64.returnValues ra' =
        Discv5.Requirements.NodeCount.X86_64.returnValues rb' ∧
      PublicCountResult a (countCallState a la) ra' ⟨58, by decide⟩ ra.regs.rax 1 ∧
      PublicCountResult b (countCallState b lb) rb' ⟨58, by decide⟩ rb.regs.rax 1 := by
  obtain ⟨ra', ca, completedA, _, valA, pcA, liveA, spA, memA⟩ := count_completed entryA runA equalA findA bucketA acceptedA fitsA
  obtain ⟨rb', cb, completedB, _, valB, pcB, liveB, spB, memB⟩ := count_completed entryB runB equalB findB bucketB acceptedB fitsB
  have entryA' := count_entry entryA runA equalA findA bucketA acceptedA fitsA
  have entryB' := count_entry entryB runB equalB findB bucketB acceptedB fitsB
  have baseA := (count_call_registers entryA runA equalA findA bucketA acceptedA fitsA).2.2.2.2
  have baseB := (count_call_registers entryB runB equalB findB bucketB acceptedB fitsB).2.2.2.2
  have scopeA := count_scope entryA (count_regions entryA runA equalA findA bucketA acceptedA fitsA)
  have scopeB := count_scope entryB (count_regions entryB runB equalB findB bucketB acceptedB fitsB)
  obtain ⟨_, actualA, _, _, rfl⟩ := count_completed_granted entryA entryA' baseA scopeA completedA
  obtain ⟨_, actualB, _, _, rfl⟩ := count_completed_granted entryB entryB' baseB scopeB completedB
  have pub := public_count_child entryA entryB same runA runB equalA equalB findA findB bucketA bucketB
    bucketEq acceptedA acceptedB fitsA fitsB
  have shared := X86_64.discv5_node_count.equal.concurrency (countAuthority ga) (countAuthority gb)
    _ _ _ _ _ _ entryA' entryB' pub completedA completedB
  have fullA := (count_prelude entryA runA equalA findA bucketA acceptedA fitsA admittedA).append actualA
  have fullB := (count_prelude entryB runB equalB findB bucketB acceptedB fitsB admittedB).append actualB
  have prelude : countPrelude a = countPrelude b := by simp only [countPrelude, same.pc, same.sp]
  have referenceA := valA.trans (count_result entryA runA equalA findA bucketA acceptedA fitsA)
  have referenceB := valB.trans (count_result entryB runB equalB findB bucketB acceptedB fitsB)
  refine ⟨ra', rb', ca, cb, _, completedA, completedB, fullA, ?_, shared.2.2.2,
    ⟨pcA, liveA, spA, memA, referenceA⟩, ⟨pcB, liveB, spB, memB, referenceB⟩⟩
  rw [prelude, shared.2.2.1, pub.1]
  exact fullB

theorem count_compare_exact {g : Grants} {initial counted : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨58, by decide⟩ counted) :
    Replay initial.rip (continuation initial) counted
      [event initial.rip ⟨58, by decide⟩, event initial.rip ⟨59, by decide⟩] (countCompared initial counted) ∧
      Cursor initial ⟨60, by decide⟩ (countCompared initial counted) := by
  obtain ⟨move, saved⟩ := start.moveAt (j := ⟨59, by decide⟩) entry .r12 .rdx 3
    (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨59, by decide⟩ (countSaved initial counted) at saved
  have effect : step (instructionAt ⟨59, by decide⟩) (countSaved initial counted) = countCompared initial counted := by
    change step ⟨.bin .cmp .q (.reg .rax) (.imm 16), 4⟩ _ = _
    rw [step_cmp_reg_imm .q .rax 16 saved.live, saved.pc, site_add _ ⟨59, by decide⟩ ⟨60, by decide⟩ 4#64 (by decide +kernel)]
    simp [countCompared, Cpu.getReg, Regs.get, Value.trunc_q]
  have obs : observe (countSaved initial counted) (instructionAt ⟨59, by decide⟩) = event initial.rip ⟨59, by decide⟩ := by
    change (⟨(countSaved initial counted).rip, 4, none, none⟩ : Access) = _
    unfold event
    rw [saved.pc]
    rfl
  have path := saved.instruction entry effect obs
  have cursor : Cursor initial ⟨60, by decide⟩ (countCompared initial counted) := ⟨rfl, saved.live, saved.image⟩
  exact ⟨move.append path, cursor⟩

theorem second_count_compare_exact {g : Grants} {initial counted : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨67, by decide⟩ counted) :
    Replay initial.rip (continuation initial) counted
      [event initial.rip ⟨67, by decide⟩, event initial.rip ⟨68, by decide⟩] (secondCountCompared initial counted) ∧
      Cursor initial ⟨69, by decide⟩ (secondCountCompared initial counted) := by
  obtain ⟨move, saved⟩ := start.moveAt (j := ⟨68, by decide⟩) entry .r12 .rdx 3
    (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨68, by decide⟩ (secondCountSaved initial counted) at saved
  have effect : step (instructionAt ⟨68, by decide⟩) (secondCountSaved initial counted) = secondCountCompared initial counted := by
    change step ⟨.bin .cmp .q (.reg .rax) (.imm 10), 4⟩ _ = _
    rw [step_cmp_reg_imm .q .rax 10 saved.live, saved.pc, site_add _ ⟨68, by decide⟩ ⟨69, by decide⟩ 4#64 (by decide +kernel)]
    simp [secondCountCompared, Cpu.getReg, Regs.get, Value.trunc_q]
  have obs : observe (secondCountSaved initial counted) (instructionAt ⟨68, by decide⟩) = event initial.rip ⟨68, by decide⟩ := by
    change (⟨(secondCountSaved initial counted).rip, 4, none, none⟩ : Access) = _
    unfold event
    rw [saved.pc]
    rfl
  have path := saved.instruction entry effect obs
  have cursor : Cursor initial ⟨69, by decide⟩ (secondCountCompared initial counted) := ⟨rfl, saved.live, saved.image⟩
  exact ⟨move.append path, cursor⟩
def firstSelectionEvents (s : Cpu) : List Access :=
  [event s.rip ⟨58, by decide⟩, event s.rip ⟨59, by decide⟩, event s.rip ⟨60, by decide⟩,
    event s.rip ⟨61, by decide⟩, event s.rip ⟨62, by decide⟩]

theorem first_ready_exact {g : Grants} {initial counted : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨58, by decide⟩ counted) (small : counted.regs.rax.toNat < 16) :
    Replay initial.rip (continuation initial) counted (firstSelectionEvents initial) (firstReady initial counted) ∧
      Cursor initial ⟨72, by decide⟩ (firstReady initial counted) := by
  obtain ⟨prior, compare⟩ := count_compare_exact entry start
  obtain ⟨_, _, _, flag, _⟩ := start.countCompare entry
  have edge := compare.branchAt (j := ⟨61, by decide⟩) entry .ae 8 false 2 (by decide +kernel)
      (by simp [Cc.eval, flag, small]) (by decide +kernel)
  have cursor : Cursor initial ⟨61, by decide⟩ (availableFirst initial counted) := edge.2
  obtain ⟨setType, typed⟩ := cursor.immAt (j := ⟨62, by decide⟩) entry .r14 1 6
    (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨62, by decide⟩ (firstTyped initial counted) at typed
  obtain ⟨jump, ready⟩ := typed.jumpAt (j := ⟨72, by decide⟩) entry 34 (by decide +kernel) (by decide +kernel)
  exact ⟨((prior.append edge.1).append setType).append jump, ready⟩

theorem count_second_prepare_exact {g : Grants} {initial counted : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨58, by decide⟩ counted) (full : ¬counted.regs.rax.toNat < 16) :
    Replay initial.rip (continuation initial) counted
      [event initial.rip ⟨58, by decide⟩, event initial.rip ⟨59, by decide⟩, event initial.rip ⟨60, by decide⟩,
        event initial.rip ⟨63, by decide⟩, event initial.rip ⟨64, by decide⟩, event initial.rip ⟨65, by decide⟩]
      (countSecondArg3 initial counted) ∧
      Cursor initial ⟨66, by decide⟩ (countSecondArg3 initial counted) := by
  obtain ⟨prior, compare⟩ := count_compare_exact entry start
  obtain ⟨_, _, _, flag, _⟩ := start.countCompare entry
  have edge := compare.branchAt (j := ⟨63, by decide⟩) entry .ae 8 true 2 (by decide +kernel)
      (by simp [Cc.eval, flag, full]) (by decide +kernel)
  have edgeCursor : Cursor initial ⟨63, by decide⟩ (fullBucketState initial counted) := edge.2
  obtain ⟨a, ac⟩ := edgeCursor.moveAt (j := ⟨64, by decide⟩) entry .rdi .r15 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨64, by decide⟩ (countSecondArg1 initial counted) at ac
  obtain ⟨b, bc⟩ := ac.moveAt (j := ⟨65, by decide⟩) entry .rsi .r13 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨65, by decide⟩ (countSecondArg2 initial counted) at bc
  obtain ⟨c, cc⟩ := bc.immAt (j := ⟨66, by decide⟩) entry .rdx 2 5 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨66, by decide⟩ (countSecondArg3 initial counted) at cc
  exact ⟨(((prior.append edge.1).append a).append b).append c, cc⟩

def secondCountPrelude (s : Cpu) : List Access :=
  [event s.rip ⟨58, by decide⟩, event s.rip ⟨59, by decide⟩, event s.rip ⟨60, by decide⟩,
   event s.rip ⟨63, by decide⟩, event s.rip ⟨64, by decide⟩, event s.rip ⟨65, by decide⟩, callEvent s ⟨66, by decide⟩]

theorem count_second_prelude {g : Grants} {initial counted : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨58, by decide⟩ counted) (full : ¬counted.regs.rax.toNat < 16)
    (sp : counted.regs.rsp = initial.regs.rsp - 88#64) :
    Replay initial.rip (continuation initial) counted (secondCountPrelude initial) (countSecondCallState initial counted) := by
  obtain ⟨setup, cursor⟩ := count_second_prepare_exact entry start full
  have call := cursor.nativeSecondCountCall entry
  have access : observe (countSecondArg3 initial counted) (instructionAt ⟨66, by decide⟩) =
      callEvent initial ⟨66, by decide⟩ := by
    change (⟨(countSecondArg3 initial counted).rip,5,none,some (counted.regs.rsp-8#64,8)⟩ : Access) = _
    rw [cursor.pc, sp, BitVec.sub_sub]
    rfl
  rw [access] at call
  exact setup.append call

theorem public_second_count_child {ga gb : Grants} {a b ua ub ta tb fa fb ra rb la lb ca cb : Cpu}
    {left right : EthLib.Networking.Enr.Enr} {sa sb : List (Fin 14)}
    {ea eb : List Discv5.NodeFind.X86_64.Access} {ba bb : List Discv5.Bucket.X86_64.Access}
    {ia ib : List Discv5.IPFits.X86_64.Access} {ta' tb' : List Discv5.Model.NodeCount.X86_64.Observation}
    (entryA : Entry ga a left) (entryB : Entry gb b right) (same : PublicEq a b left right)
    (runA : Discv5.ENREndpoint.X86_64.Run (endpointCallState a) ua)
    (runB : Discv5.ENREndpoint.X86_64.Run (endpointCallState b) ub)
    (equalA : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState a ua) ta sa)
    (equalB : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState b ub) tb sb)
    (findA : Discv5.NodeFind.X86_64.Completed (findCallState a ta) fa ea)
    (findB : Discv5.NodeFind.X86_64.Completed (findCallState b tb) fb eb)
    (bucketA : Discv5.Bucket.X86_64.Completed (bucketCallState a fa) ra ba)
    (bucketB : Discv5.Bucket.X86_64.Completed (bucketCallState b fb) rb bb)
    (bucketEq : ra.regs.rax = rb.regs.rax)
    (acceptedA : (Discv5.ENREndpoint.reference (inputFields a)).1 ≠ 0#64)
    (acceptedB : (Discv5.ENREndpoint.reference (inputFields b)).1 ≠ 0#64)
    (fitsA : Discv5.IPFits.X86_64.Completed (fitsCallState a ra) la ia)
    (fitsB : Discv5.IPFits.X86_64.Completed (fitsCallState b rb) lb ib)
    (countA : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState a la) ca ta')
    (countB : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState b lb) cb tb')
    (frameA : PublicCountResult a (countCallState a la) ca ⟨58, by decide⟩ ra.regs.rax 1)
    (frameB : PublicCountResult b (countCallState b lb) cb ⟨58, by decide⟩ rb.regs.rax 1) :
    Discv5.Requirements.NodeCount.X86_64.PublicEq (countSecondCallState a ca) (countSecondCallState b cb) := by
  have regsA := count_second_registers entryA runA equalA findA bucketA acceptedA fitsA countA frameA.sp
  have regsB := count_second_registers entryB runB equalB findB bucketB acceptedB fitsB countB frameB.sp
  have regionsA := count_second_regions entryA runA equalA findA bucketA acceptedA fitsA countA frameA.sp frameA.memory
  have regionsB := count_second_regions entryB runB equalB findB bucketB acceptedB fitsB countB frameB.sp frameB.memory
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [regsA.2.2.2.2.1, regsB.2.2.2.2.1, same.pc]
  · simp only [Discv5.Requirements.NodeCount.X86_64.scratch, regsA.1, regsB.1, same.scratch]
  · have ta := congrArg Region.base regionsA.2.2.1
    have tb := congrArg Region.base regionsB.2.2.1
    change Discv5.Model.NodeCount.X86_64.tableBase (countSecondCallState a ca) = tableBase a at ta
    change Discv5.Model.NodeCount.X86_64.tableBase (countSecondCallState b cb) = tableBase b at tb
    rw [ta, tb]
    simp only [tableBase, same.stateAddress]
  · simp only [Discv5.Requirements.NodeCount.X86_64.bucket, regsA.2.1, regsB.2.1, bucketEq]
  · simp only [Discv5.Requirements.NodeCount.X86_64.kind, regsA.2.2.1, regsB.2.2.1]
  · simp only [Discv5.Requirements.NodeCount.X86_64.stack, regsA.2.2.2.1, regsB.2.2.2.1, same.sp]
  · rw [count_second_return, count_second_return, same.pc]
  · intro i fit
    rw [count_second_slot entryA runA equalA findA bucketA acceptedA fitsA countA frameA.sp frameA.live frameA.memory fit,
      count_second_slot entryB runB equalB findB bucketB acceptedB fitsB countB frameB.sp frameB.live frameB.memory fit]
    have slot := same.slots i fit
    simp only [Discv5.NodeAdd.Slot.countView, slot.marker, slot.bucket, slot.added]

theorem public_second_count_phase {ga gb : Grants} {a b ua ub ta tb fa fb ra rb la lb ca cb : Cpu}
    {left right : EthLib.Networking.Enr.Enr} {sa sb : List (Fin 14)}
    {ea eb : List Discv5.NodeFind.X86_64.Access} {ba bb : List Discv5.Bucket.X86_64.Access}
    {ia ib : List Discv5.IPFits.X86_64.Access} {ta' tb' : List Discv5.Model.NodeCount.X86_64.Observation}
    (entryA : Entry ga a left) (entryB : Entry gb b right) (same : PublicEq a b left right)
    (runA : Discv5.ENREndpoint.X86_64.Run (endpointCallState a) ua)
    (runB : Discv5.ENREndpoint.X86_64.Run (endpointCallState b) ub)
    (equalA : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState a ua) ta sa)
    (equalB : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState b ub) tb sb)
    (findA : Discv5.NodeFind.X86_64.Completed (findCallState a ta) fa ea)
    (findB : Discv5.NodeFind.X86_64.Completed (findCallState b tb) fb eb)
    (bucketA : Discv5.Bucket.X86_64.Completed (bucketCallState a fa) ra ba)
    (bucketB : Discv5.Bucket.X86_64.Completed (bucketCallState b fb) rb bb)
    (bucketEq : ra.regs.rax = rb.regs.rax)
    (acceptedA : (Discv5.ENREndpoint.reference (inputFields a)).1 ≠ 0#64)
    (acceptedB : (Discv5.ENREndpoint.reference (inputFields b)).1 ≠ 0#64)
    (fitsA : Discv5.IPFits.X86_64.Completed (fitsCallState a ra) la ia)
    (fitsB : Discv5.IPFits.X86_64.Completed (fitsCallState b rb) lb ib)
    (countA : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState a la) ca ta')
    (countB : Discv5.Requirements.NodeCount.X86_64.Completed (countCallState b lb) cb tb')
    (frameA : PublicCountResult a (countCallState a la) ca ⟨58, by decide⟩ ra.regs.rax 1)
    (frameB : PublicCountResult b (countCallState b lb) cb ⟨58, by decide⟩ rb.regs.rax 1)
    (fullA : ¬ca.regs.rax.toNat < 16) (fullB : ¬cb.regs.rax.toNat < 16) :
    ∃ ra' rb' ea eb events,
      Discv5.Requirements.NodeCount.X86_64.Completed (countSecondCallState a ca) ra' ea ∧
      Discv5.Requirements.NodeCount.X86_64.Completed (countSecondCallState b cb) rb' eb ∧
      Replay a.rip (continuation a) ca events ra' ∧ Replay b.rip (continuation b) cb events rb' ∧
      Discv5.Requirements.NodeCount.X86_64.returnValues ra' =
        Discv5.Requirements.NodeCount.X86_64.returnValues rb' ∧
      PublicCountResult a (countSecondCallState a ca) ra' ⟨67, by decide⟩ ra.regs.rax 2 ∧
      PublicCountResult b (countSecondCallState b cb) rb' ⟨67, by decide⟩ rb.regs.rax 2 := by
  obtain ⟨ra', traceA, completedA, _, valA, pcA, liveA, spA, memA⟩ :=
    count_second_completed entryA runA equalA findA bucketA acceptedA fitsA countA frameA.sp frameA.live frameA.memory
  obtain ⟨rb', traceB, completedB, _, valB, pcB, liveB, spB, memB⟩ :=
    count_second_completed entryB runB equalB findB bucketB acceptedB fitsB countB frameB.sp frameB.live frameB.memory
  have entryA' := count_second_entry entryA runA equalA findA bucketA acceptedA fitsA countA frameA.sp frameA.live frameA.memory
  have entryB' := count_second_entry entryB runB equalB findB bucketB acceptedB fitsB countB frameB.sp frameB.live frameB.memory
  have pcEntryA := (count_second_registers entryA runA equalA findA bucketA acceptedA fitsA countA frameA.sp).2.2.2.2.1
  have pcEntryB := (count_second_registers entryB runB equalB findB bucketB acceptedB fitsB countB frameB.sp).2.2.2.2.1
  have scopeA := count_scope entryA (count_second_regions entryA runA equalA findA bucketA acceptedA fitsA countA frameA.sp frameA.memory)
  have scopeB := count_scope entryB (count_second_regions entryB runB equalB findB bucketB acceptedB fitsB countB frameB.sp frameB.memory)
  obtain ⟨_, actualA, _, _, rfl⟩ := count_completed_granted entryA entryA' pcEntryA scopeA completedA
  obtain ⟨_, actualB, _, _, rfl⟩ := count_completed_granted entryB entryB' pcEntryB scopeB completedB
  have startA := count_return_cursor entryA runA equalA findA bucketA acceptedA fitsA ca frameA.pc frameA.live frameA.memory
  have startB := count_return_cursor entryB runB equalB findB bucketB acceptedB fitsB cb frameB.pc frameB.live frameB.memory
  have prepA := count_second_prelude entryA startA fullA frameA.sp
  have prepB := count_second_prelude entryB startB fullB frameB.sp
  have pub := public_second_count_child entryA entryB same runA runB equalA equalB findA findB bucketA bucketB
    bucketEq acceptedA acceptedB fitsA fitsB countA countB frameA frameB
  have shared := X86_64.discv5_node_count.equal.concurrency (countAuthority ga) (countAuthority gb)
    _ _ _ _ _ _ entryA' entryB' pub completedA completedB
  have referenceA := valA.trans (count_second_result entryA runA equalA findA bucketA acceptedA fitsA countA frameA.sp frameA.live frameA.memory)
  have referenceB := valB.trans (count_second_result entryB runB equalB findB bucketB acceptedB fitsB countB frameB.sp frameB.live frameB.memory)
  have prelude : secondCountPrelude a = secondCountPrelude b := by simp only [secondCountPrelude, callEvent, same.pc, same.sp]
  refine ⟨ra', rb', traceA, traceB, _, completedA, completedB, prepA.append actualA, ?_, shared.2.2.2,
    ⟨pcA, liveA, spA, memA, referenceA⟩, ⟨pcB, liveB, spB, memB, referenceB⟩⟩
  rw [prelude, shared.2.2.1, pub.1]
  exact prepB.append actualB

def slotEvents (s : Cpu) (slot : Val) : List Access :=
  if slot = 0#64 then
    [event s.rip ⟨72, by decide⟩, event s.rip ⟨73, by decide⟩, event s.rip ⟨74, by decide⟩,
      event s.rip ⟨109, by decide⟩] ++ returnEvents s
  else installEvents s slot

theorem public_slot_events {a b : Cpu} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq a b left right) (slot : Val) : slotEvents a slot = slotEvents b slot := by
  simp only [slotEvents, same.pc, public_return_events same, public_install_events same]

def replacementChooseEvents (s : Cpu) (small : Prop) [Decidable small] : List Access :=
  [event s.rip ⟨67, by decide⟩, event s.rip ⟨68, by decide⟩, event s.rip ⟨69, by decide⟩] ++
    (if small then [] else [event s.rip ⟨70, by decide⟩]) ++ [event s.rip ⟨71, by decide⟩]

theorem null_slot_exact {g : Grants} {initial child ready : Cpu}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (cursor : Cursor initial ⟨72, by decide⟩ ready) (empty : ready.regs.r12 = 0#64)
    (sp : ready.regs.rsp = initial.regs.rsp - 88#64)
    (prior : ∀ p, AboveFrame initial p → ready.mem.read p = child.mem.read p) :
    ∃ finished, Replay initial.rip (continuation initial) ready (slotEvents initial 0#64) finished ∧
      finished.rip = continuation initial := by
  obtain ⟨path, endCursor⟩ := slot_decision_exact entry cursor
  simp only [empty, if_pos] at path endCursor
  let s := (slotTested initial ready).setRip (sitePC initial.rip ⟨109, by decide⟩)
  have saved := saved_from_above entry run (s := s) prior
  have stack : s.regs.rsp = initial.regs.rsp - 88#64 := sp
  obtain ⟨finished, execution, rip⟩ := finish_exact entry endCursor stack saved.1 saved.2
  exact ⟨finished, path.append execution, rip⟩

theorem first_selection_exact {g : Grants} {initial child final found result last counted : Cpu} {sites : List (Fin 14)}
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
    ∃ finished, Replay initial.rip (continuation initial) counted
      (firstSelectionEvents initial ++ slotEvents initial counted.regs.rdx) finished ∧
      finished.rip = continuation initial := by
  have start := count_return_cursor entry run equalDone done bucketDone accepted fitsDone counted pc alive mem
  obtain ⟨path, cursor⟩ := first_ready_exact entry start small
  obtain ⟨_, _, _, slot, _, _⟩ := start.firstReady entry small
  have prior : ∀ p, AboveFrame initial p → (firstReady initial counted).mem.read p = child.mem.read p := by
    intro p hp
    exact first_ready_above entry run equalDone done bucketDone accepted fitsDone mem hp
  by_cases empty : counted.regs.rdx = 0#64
  · have isEmpty : (firstReady initial counted).regs.r12 = 0#64 := slot.trans empty
    have stack : (firstReady initial counted).regs.rsp = initial.regs.rsp - 88#64 := by
      simpa [firstReady, firstTyped, availableFirst, countCompared, countSaved, movePC,
        Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView_q] using sp
    obtain ⟨finished, tail, rip⟩ := null_slot_exact entry run cursor isEmpty stack prior
    refine ⟨finished, ?_, rip⟩
    simpa only [empty] using path.append tail
  · have facts := first_zero_ready entry run equalDone done bucketDone accepted fitsDone complete sp alive mem value empty
    have base := first_ready_scratch entry run equalDone done bucketDone accepted fitsDone complete
    have source := first_ready_enr entry run equalDone done bucketDone accepted fitsDone complete
    have record := first_ready_record entry run equalDone done bucketDone accepted fitsDone complete
    obtain ⟨finished, tail, rip⟩ := native_install_exact entry run facts cursor base source record prior
    refine ⟨finished, ?_, rip⟩
    simpa only [slot, slotEvents, empty, if_false] using path.append tail

theorem replacement_ready_exact {g : Grants} {initial counted : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨67, by decide⟩ counted) :
    Replay initial.rip (continuation initial) counted
      (replacementChooseEvents initial (counted.regs.rax.toNat < 10)) (replacementReady initial counted) ∧
      Cursor initial ⟨72, by decide⟩ (replacementReady initial counted) := by
  obtain ⟨prior, compare⟩ := second_count_compare_exact entry start
  obtain ⟨_, _, _, flag, _⟩ := start.secondCountCompare entry
  by_cases small : counted.regs.rax.toNat < 10
  · have edge := compare.branchAt (j := ⟨71, by decide⟩) entry .b 3 true 2 (by decide +kernel)
      (by simp [Cc.eval, flag, small]) (by decide +kernel)
    have cursor : Cursor initial ⟨71, by decide⟩ (replacementChoice initial counted) := by
      simpa [replacementChoice, small] using edge.2
    obtain ⟨step, next⟩ := cursor.immAt (j := ⟨72, by decide⟩) entry .r14 2 6
      (by decide +kernel) (by decide +kernel)
    simp only [replacementChoice, small, if_pos] at step
    refine ⟨?_, next⟩
    simpa only [replacementChooseEvents, small, if_pos, replacementReady, replacementChoice] using
      (prior.append edge.1).append step
  · have edge := compare.branchAt (j := ⟨70, by decide⟩) entry .b 3 false 2 (by decide +kernel)
      (by simp [Cc.eval, flag, small]) (by decide +kernel)
    obtain ⟨move, moved⟩ := edge.2.moveAt (j := ⟨71, by decide⟩) entry .r12 .rcx 3
      (by decide +kernel) (by decide +kernel)
    have rcx : ((secondCountCompared initial counted).setRip (sitePC initial.rip ⟨70, by decide⟩)).regs.get .rcx = counted.regs.rcx := by
      simp [secondCountCompared, secondCountSaved, movePC, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, Value.writeView_q]
    rw [rcx] at move moved
    have cursor : Cursor initial ⟨71, by decide⟩ (replacementChoice initial counted) := by
      simpa [replacementChoice, small] using moved
    obtain ⟨step, next⟩ := cursor.immAt (j := ⟨72, by decide⟩) entry .r14 2 6
      (by decide +kernel) (by decide +kernel)
    simp only [replacementChoice, small, if_false] at step
    refine ⟨?_, next⟩
    simpa only [replacementChooseEvents, small, if_false, replacementReady, replacementChoice] using
      ((prior.append edge.1).append move).append step

theorem replacement_selection_exact {g : Grants} {initial child final found result last counted second : Cpu} {sites : List (Fin 14)}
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
    ∃ finished, Replay initial.rip (continuation initial) second
      (replacementChooseEvents initial (second.regs.rax.toNat < 10) ++
        slotEvents initial (replacementReady initial second).regs.r12) finished ∧
      finished.rip = continuation initial := by
  have start := count_second_return_cursor entry run equalDone done bucketDone accepted fitsDone sp mem second pc secondLive secondMem
  obtain ⟨path, cursor⟩ := replacement_ready_exact entry start
  have prior : ∀ p, AboveFrame initial p → (replacementReady initial second).mem.read p = child.mem.read p := by
    intro p hp
    exact replacement_ready_above entry run equalDone done bucketDone accepted fitsDone sp mem secondMem hp
  by_cases empty : (replacementReady initial second).regs.r12 = 0#64
  · have stack : (replacementReady initial second).regs.rsp = initial.regs.rsp - 88#64 := by
      by_cases small : second.regs.rax.toNat < 10 <;>
        simpa [replacementReady, replacementChoice, small, secondCountCompared, secondCountSaved, movePC,
          Cpu.setRip, Cpu.setReg, Regs.set, Value.writeView_q] using secondSp
    obtain ⟨finished, tail, rip⟩ := null_slot_exact entry run cursor empty stack prior
    refine ⟨finished, ?_, rip⟩
    simpa only [empty] using path.append tail
  · have facts := replacement_zero_ready entry run equalDone done bucketDone accepted fitsDone complete sp alive mem
        completeSecond secondSp secondLive secondMem value empty
    have base := replacement_ready_scratch entry run equalDone done bucketDone accepted fitsDone complete sp alive mem completeSecond
    have source := replacement_ready_enr entry run equalDone done bucketDone accepted fitsDone complete sp alive mem completeSecond
    have record := replacement_ready_record entry run equalDone done bucketDone accepted fitsDone complete sp alive mem completeSecond
    obtain ⟨finished, tail, rip⟩ := native_install_exact entry run facts cursor base source record prior
    refine ⟨finished, ?_, rip⟩
    simpa only [slotEvents, empty, if_false] using path.append tail


theorem public_absent_phase {ga gb : Grants} {a b ua ub ta tb fa fb : Cpu}
    {left right : EthLib.Networking.Enr.Enr} {sa sb : List (Fin 14)}
    {ea eb : List Discv5.NodeFind.X86_64.Access}
    (entryA : Entry ga a left) (entryB : Entry gb b right) (same : PublicEq a b left right)
    (runA : Discv5.ENREndpoint.X86_64.Run (endpointCallState a) ua)
    (runB : Discv5.ENREndpoint.X86_64.Run (endpointCallState b) ub)
    (equalA : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState a ua) ta sa)
    (equalB : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState b ub) tb sb)
    (findA : Discv5.NodeFind.X86_64.Completed (findCallState a ta) fa ea)
    (findB : Discv5.NodeFind.X86_64.Completed (findCallState b tb) fb eb)
    (absentA : findIndex a left = none) (absentB : findIndex b right = none)
    (acceptedA : (Discv5.ENREndpoint.reference (inputFields a)).1 ≠ 0#64)
    (acceptedB : (Discv5.ENREndpoint.reference (inputFields b)).1 ≠ 0#64) :
    ∃ ra rb events,
      Replay a.rip (continuation a) fa events ra ∧ Replay b.rip (continuation b) fb events rb ∧
      ra.rip = continuation a ∧ rb.rip = continuation b := by
  obtain ⟨ba, bb, _, _, bucketTrace, bucketA, bucketB, beforeBucketA, beforeBucketB, bucketEq⟩ :=
    public_bucket_phase entryA entryB same runA runB equalA equalB findA findB absentA absentB
  obtain ⟨ia, ib, _, _, fitsTrace, fitsA, fitsB, beforeFitsA, beforeFitsB, fitsEq⟩ :=
    public_fits_phase entryA entryB same runA runB equalA equalB findA findB bucketA bucketB bucketEq acceptedA acceptedB
  have beforeA := beforeBucketA.append beforeFitsA
  have beforeB := beforeBucketB.append beforeFitsB
  by_cases deny : ia.regs.rax = 0#64
  · obtain ⟨ra, tailA, returnedA⟩ := admission_denied_tail_exact entryA runA equalA findA bucketA acceptedA fitsA deny
    obtain ⟨rb, tailB, returnedB⟩ := admission_denied_tail_exact entryB runB equalB findB bucketB acceptedB fitsB
      (fitsEq.symm.trans deny)
    refine ⟨ra, rb, _, beforeA.append tailA, ?_, returnedA, returnedB⟩
    simpa only [public_return_events same, same.pc] using beforeB.append tailB
  · have allowB : ib.regs.rax ≠ 0#64 := fun zero => deny (fitsEq.trans zero)
    obtain ⟨ca, cb, _, _, countTrace, countA, countB, beforeCountA, beforeCountB, countEq, frameA, frameB⟩ :=
      public_count_phase entryA entryB same runA runB equalA equalB findA findB bucketA bucketB bucketEq acceptedA acceptedB
        fitsA fitsB deny allowB
    have throughA := beforeA.append beforeCountA
    have throughB := beforeB.append beforeCountB
    have countAmount : ca.regs.rax = cb.regs.rax := congrArg Prod.fst countEq
    by_cases small : ca.regs.rax.toNat < 16
    · have smallB : cb.regs.rax.toNat < 16 := countAmount ▸ small
      have slot : ca.regs.rdx = cb.regs.rdx := congrArg (fun x => x.2.1) countEq
      obtain ⟨ra, tailA, returnedA⟩ :=
        first_selection_exact entryA runA equalA findA bucketA acceptedA fitsA countA
          frameA.pc frameA.live frameA.sp frameA.memory frameA.value small
      obtain ⟨rb, tailB, returnedB⟩ :=
        first_selection_exact entryB runB equalB findB bucketB acceptedB fitsB countB
          frameB.pc frameB.live frameB.sp frameB.memory frameB.value smallB
      refine ⟨ra, rb, _, throughA.append tailA, ?_, returnedA, returnedB⟩
      have exactPrelude : firstSelectionEvents a = firstSelectionEvents b := by simp only [firstSelectionEvents, same.pc]
      rw [exactPrelude, slot, public_slot_events same]
      exact throughB.append tailB
    · have fullB : ¬cb.regs.rax.toNat < 16 := countAmount ▸ small
      obtain ⟨sa', sb', _, _, secondTrace, secondA, secondB, beforeSecondA, beforeSecondB, secondEq, stateA, stateB⟩ :=
        public_second_count_phase entryA entryB same runA runB equalA equalB findA findB bucketA bucketB bucketEq
          acceptedA acceptedB fitsA fitsB countA countB frameA frameB small fullB
      obtain ⟨ra, tailA, returnedA⟩ :=
        replacement_selection_exact entryA runA equalA findA bucketA acceptedA fitsA countA frameA.sp frameA.live
          frameA.memory secondA stateA.pc stateA.live stateA.sp stateA.memory stateA.value
      obtain ⟨rb, tailB, returnedB⟩ :=
        replacement_selection_exact entryB runB equalB findB bucketB acceptedB fitsB countB frameB.sp frameB.live
          frameB.memory secondB stateB.pc stateB.live stateB.sp stateB.memory stateB.value
      have cursorA := count_second_return_cursor entryA runA equalA findA bucketA acceptedA fitsA frameA.sp frameA.memory
        sa' stateA.pc stateA.live stateA.memory
      have cursorB := count_second_return_cursor entryB runB equalB findB bucketB acceptedB fitsB frameB.sp frameB.memory
        sb' stateB.pc stateB.live stateB.memory
      obtain ⟨_, _, _, choiceA, _, _⟩ := cursorA.replacementReady entryA
      obtain ⟨_, _, _, choiceB, _, _⟩ := cursorB.replacementReady entryB
      have amount : sa'.regs.rax = sb'.regs.rax := congrArg Prod.fst secondEq
      have free : sa'.regs.rdx = sb'.regs.rdx := congrArg (fun x => x.2.1) secondEq
      have oldest : sa'.regs.rcx = sb'.regs.rcx := congrArg (fun x => x.2.2) secondEq
      have slot : (replacementReady a sa').regs.r12 = (replacementReady b sb').regs.r12 := by
        rw [choiceA, choiceB, amount, free, oldest]
      have exactPrelude : replacementChooseEvents a (sa'.regs.rax.toNat < 10) =
          replacementChooseEvents b (sb'.regs.rax.toNat < 10) := by
        simp only [replacementChooseEvents, amount, same.pc]
      refine ⟨ra, rb, _, (throughA.append beforeSecondA).append tailA, ?_, returnedA, returnedB⟩
      rw [exactPrelude, slot, public_slot_events same]
      exact (throughB.append beforeSecondB).append tailB

end Discv5.NodeAdd.X86_64
