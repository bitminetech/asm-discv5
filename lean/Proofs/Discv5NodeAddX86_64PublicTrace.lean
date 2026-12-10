import Proofs.Discv5NodeAddX86_64PublicReference
import Proofs.Discv5NodeAddX86_64Loan

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline

set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

theorem public_endpoint_child {ga gb : Grants} {a b : Cpu} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry ga a left) (entryB : Entry gb b right) (same : PublicEq a b left right) :
    Discv5.ENREndpoint.X86_64.PublicEq (endpointCallState a) (endpointCallState b) := by
  have ra := endpoint_call_registers a
  have rb := endpoint_call_registers b
  have fa := endpoint_fields entryA
  have fb := endpoint_fields entryB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ra.2.2.2, rb.2.2.2, same.pc]
  · simpa [Discv5.ENREndpoint.X86_64.source, ra.1, rb.1, enrBase] using same.enrAddress
  · simp [Discv5.ENREndpoint.X86_64.destination, ra.2.1, rb.2.1, same.sp]
  · simp [ra.2.2.1, rb.2.2.1, same.sp]
  · rw [endpoint_call_return, endpoint_call_return, same.pc]
  · rw [fa, fb]; exact same.layout4
  · rw [fa, fb]; exact same.layout6
  · rw [fa, fb]; exact same.specific6
  · rw [fa, fb]; exact same.inherit4
  · rw [fa, fb]; exact same.zeroPort4
  · rw [fa, fb]; exact same.zeroPort6

def endpointPrelude (s : Cpu) : List Access :=
  (prologueTrace s 6 ++ [event s.rip ⟨6, by decide⟩]) ++
    [event s.rip ⟨7, by decide⟩, event s.rip ⟨8, by decide⟩, event s.rip ⟨9, by decide⟩,
     event s.rip ⟨10, by decide⟩, event s.rip ⟨11, by decide⟩] ++
    [⟨sitePC s.rip ⟨12, by decide⟩, 5, none, some (s.regs.rsp-96#64,8)⟩]

theorem endpoint_prelude {g : Grants} {s : Cpu} (entry : Entry g s enr) :
    Replay s.rip (continuation s) s (endpointPrelude s) (endpointCallState s) := by
  have prelude := ((native_frame entry).append (native_setup entry).1).append (native_endpoint_call entry)
  have start := (native_setup entry).2
  have observed : observe (setup5 s) (instructionAt ⟨12, by decide⟩) =
      ⟨sitePC s.rip ⟨12, by decide⟩, 5, none, some (s.regs.rsp-96#64,8)⟩ := by
    change (⟨(setup5 s).rip, 5, none, some ((setup5 s).regs.rsp-8#64,8)⟩ : Access) = _
    rw [start.pc, (setup_registers s).2.2.2.2.2, BitVec.sub_sub]
    rfl
  simpa only [endpointPrelude, observed, List.append_assoc] using prelude

theorem public_prelude {a b : Cpu} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq a b left right) : endpointPrelude a = endpointPrelude b := by
  have prologue : ∀ n, prologueTrace a n = prologueTrace b n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [prologueTrace, ih, prologueEvent, spillAddress, same.pc, same.sp]
  simp only [endpointPrelude, prologue, same.pc, same.sp]

def endpointEvents (s : Cpu) : List Access :=
  endpointPrelude s ++ (Discv5.ENREndpoint.X86_64.fullTrace (endpointCallState s)).map endpointAccess

theorem public_endpoint_events {ga gb : Grants} {a b : Cpu} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry ga a left) (entryB : Entry gb b right) (same : PublicEq a b left right) :
    endpointEvents a = endpointEvents b := by
  unfold endpointEvents
  rw [public_prelude same, Discv5.ENREndpoint.X86_64.public_trace (public_endpoint_child entryA entryB same)]

theorem native_endpoint_events {g : Grants} {s : Cpu} (entry : Entry g s enr) :
    ∃ t, Discv5.ENREndpoint.X86_64.Run (endpointCallState s) t ∧
      Replay s.rip (continuation s) s (endpointEvents s) t := by
  obtain ⟨t, run, path⟩ := endpoint_completed entry
  exact ⟨t, run, (endpoint_prelude entry).append path⟩

def equalDataPair : Discv5.Model.ByteEqual.X86_64.DataRead → Val × Nat
  | .inputByte p => (p,1)
  | .returnWord p => (p,8)

def replayEqualEvents (base : Val) : List (Fin 14) → List Discv5.Model.ByteEqual.X86_64.DataRead → List Access
  | [], _ => []
  | site :: rest, reads =>
    let read := site.val = 4 ∨ site.val = 5 ∨ site.val = 13
    ⟨Discv5.Model.ByteEqual.X86_64.sitePC base site, (Discv5.Model.ByteEqual.X86_64.instructionAt site).len,
      if read then reads.head?.map equalDataPair else none, none⟩ ::
      replayEqualEvents base rest (if read then reads.drop 1 else reads)

private theorem equal_observed (s : Cpu) (i : Fin 14) :
    observe s (Discv5.Model.ByteEqual.X86_64.instructionAt i) =
      ⟨s.rip, (Discv5.Model.ByteEqual.X86_64.instructionAt i).len,
        (Discv5.Model.ByteEqual.X86_64.dataRead s i).map equalDataPair, none⟩ ∧
    ((Discv5.Model.ByteEqual.X86_64.dataRead s i).isSome = true ↔
      i.val = 4 ∨ i.val = 5 ∨ i.val = 13) := by
  rcases i with ⟨i, bound⟩
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨
      i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    subst i <;>
    simp [Discv5.Model.ByteEqual.X86_64.dataRead, Discv5.Model.ByteEqual.X86_64.instructionAt,
      Discv5.Model.ByteEqual.X86_64.instructions, observe, equalDataPair]

theorem replay_equal_observations {base : Val} {s t : Cpu} {sites : List (Fin 14)}
    (path : Discv5.Model.ByteEqual.X86_64.Replay base s sites t) :
    equalTrace s sites = replayEqualEvents base sites (Discv5.Model.ByteEqual.X86_64.dataReads s sites) := by
  induction path with
  | done => rfl
  | @next u v rest site pc live fetched tail ih =>
    have obs := equal_observed u site
    simp only [equalTrace, Discv5.Model.ByteEqual.X86_64.dataReads, replayEqualEvents,
      obs.1, pc, ih]
    cases h : Discv5.Model.ByteEqual.X86_64.dataRead u site with
    | none =>
      have read : ¬(site.val = 4 ∨ site.val = 5 ∨ site.val = 13) := by
        rw [← obs.2, h]
        decide
      simp only [h, read, if_false, Option.toList_none, List.nil_append, Option.map_none]
    | some r =>
      have read : site.val = 4 ∨ site.val = 5 ∨ site.val = 13 :=
        obs.2.mp (by rw [h]; rfl)
      simp only [h, read, if_pos, Option.toList_some, List.singleton_append, List.head?_cons,
        List.drop_succ_cons, List.drop_zero]

theorem public_equal_child {ga gb : Grants} {a b ua ub : Cpu} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry ga a left) (entryB : Entry gb b right) (same : PublicEq a b left right)
    (runA : Discv5.ENREndpoint.X86_64.Run (endpointCallState a) ua)
    (runB : Discv5.ENREndpoint.X86_64.Run (endpointCallState b) ub) :
    Discv5.Requirements.ByteEqual.X86_64.PublicEq (equalCallState a ua) (equalCallState b ub) := by
  have ra := equal_call_registers entryA runA
  have rb := equal_call_registers entryB runB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ra.2.2.2.2, rb.2.2.2.2, same.pc]
  · simp [Discv5.Requirements.ByteEqual.X86_64.left, ra.1, rb.1, same.stateAddress]
  · simp [Discv5.Requirements.ByteEqual.X86_64.right, ra.2.1, rb.2.1, same.enrAddress]
  · simp [Discv5.Requirements.ByteEqual.X86_64.count, ra.2.2.1, rb.2.2.1]
  · simp [Discv5.Requirements.ByteEqual.X86_64.stack, ra.2.2.2.1, rb.2.2.2.1, same.sp]
  · rw [equal_call_return, equal_call_return, same.pc]

theorem public_equal_events {ga gb : Grants} {a b ua ub ta tb : Cpu}
    {left right : EthLib.Networking.Enr.Enr} {sa sb : List (Fin 14)}
    (entryA : Entry ga a left) (entryB : Entry gb b right) (same : PublicEq a b left right)
    (runA : Discv5.ENREndpoint.X86_64.Run (endpointCallState a) ua)
    (runB : Discv5.ENREndpoint.X86_64.Run (endpointCallState b) ub)
    (doneA : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState a ua) ta sa)
    (doneB : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState b ub) tb sb) :
    equalTrace (equalCallState a ua) sa = equalTrace (equalCallState b ub) sb := by
  have pub := public_equal_child entryA entryB same runA runB
  have child := X86_64.discv5_equal.equal.publicTrace (equalAuthority ga) (equalAuthority gb) _ _ _ _ _ _
    (equal_entry entryA runA) (equal_entry entryB runB) pub doneA doneB
  rw [replay_equal_observations doneA.1, replay_equal_observations doneB.1, child.2, child.1, pub.1]

def equalPrelude (s : Cpu) : List Access :=
  [event s.rip ⟨13, by decide⟩, event s.rip ⟨14, by decide⟩,
   ⟨sitePC s.rip ⟨15, by decide⟩, 4, some (scratchBase s+8#64,8), none⟩,
   event s.rip ⟨16, by decide⟩, event s.rip ⟨17, by decide⟩, event s.rip ⟨18, by decide⟩,
   ⟨sitePC s.rip ⟨19, by decide⟩, 5, none, some (s.regs.rsp-96#64,8)⟩]

theorem equal_prelude {g : Grants} {initial child : Cpu} (entry : Entry g initial enr)
    (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (accepted : child.regs.rax ≠ 0#64) :
    Replay initial.rip (continuation initial) child (equalPrelude initial) (equalCallState initial child) := by
  have tested := endpoint_result_test entry run
  have branch := endpoint_decision entry run
  simp only [accepted] at branch
  have cursor : Cursor initial ⟨15, by decide⟩ (acceptedState initial child) := branch.2
  have ⟨a, ac⟩ := cursor.loadAt (j := ⟨16, by decide⟩) entry .rdi {base := some .r15, disp := 8} 4 (by decide +kernel) rfl (by decide +kernel)
  change Cursor initial ⟨16, by decide⟩ (equalArg1 initial child) at ac
  have ⟨b, bc⟩ := ac.addAt (j := ⟨17, by decide⟩) entry .rdi 72 4 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨17, by decide⟩ (equalArg2 initial child) at bc
  have ⟨c, cc⟩ := bc.moveAt (j := ⟨18, by decide⟩) entry .rsi .rbx 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨18, by decide⟩ (equalArg3 initial child) at cc
  have ⟨d, dc⟩ := cc.immAt (j := ⟨19, by decide⟩) entry .rdx 32 5 (by decide +kernel) (by decide +kernel)
  have regs := endpoint_return_registers initial child run
  have addr : ({base := some .r15, disp := 8} : Ea).addr (acceptedState initial child)
      ((acceptedState initial child).rip + 4#64) = scratchBase initial+8#64 := by
    simp [Ea.addr, Ea.offset, acceptedState, testRax, Cpu.setRip, Regs.get, regs.1, scratchBase]
  have call := native_equal_call entry run accepted
  have stackEq := (equal_arguments entry run).2.2.2
  have callObs : observe (equalArg4 initial child) (instructionAt ⟨19, by decide⟩) =
      ⟨sitePC initial.rip ⟨19, by decide⟩, 5, none, some (initial.regs.rsp-96#64,8)⟩ := by
    change (⟨(equalArg4 initial child).rip, 5, none, some ((equalArg4 initial child).regs.rsp-8#64,8)⟩ : Access) = _
    change Cursor initial ⟨19, by decide⟩ (equalArg4 initial child) at dc
    rw [dc.pc, stackEq, BitVec.sub_sub]
    rfl
  simpa only [equalPrelude, addr, callObs] using
    ((((((tested.1.append branch.1).append a).append b).append c).append d).append call)

def returnEvents (s : Cpu) : List Access :=
  popTrace s 6 ++ [⟨sitePC s.rip ⟨116, by decide⟩, 1, some (s.regs.rsp,8), none⟩]

theorem public_return_events {a b : Cpu} {left right : EthLib.Networking.Enr.Enr}
    (same : PublicEq a b left right) : returnEvents a = returnEvents b := by
  have pop : ∀ n, popTrace a n = popTrace b n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp only [popTrace, ih, popEvent, spillAddress, same.pc, same.sp]
  simp only [returnEvents, pop, same.pc, same.sp]

def rejectedTail (s : Cpu) : List Access :=
  [event s.rip ⟨13, by decide⟩, event s.rip ⟨14, by decide⟩, event s.rip ⟨109, by decide⟩] ++ returnEvents s

theorem native_rejected_tail {g : Grants} {s child : Cpu} (entry : Entry g s enr)
    (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState s) child)
    (rejected : child.regs.rax = 0#64) :
    Replay s.rip (continuation s) child (rejectedTail s) (finishState s (releasedState s child)) := by
  have tested := endpoint_result_test entry run
  have branch := endpoint_decision entry run
  simp only [rejected, if_pos] at branch
  have released := release_frame entry branch.2
  have sp : (releasedState s child).regs.rsp = spillAddress s 6 := by
    change child.regs.rsp + 40#64 = _
    rw [returned_stack s child run]
    change (s.regs.rsp - 88#64) + 40#64 = s.regs.rsp - 48#64
    bv_decide
  have zero : afterPop s (releasedState s child) 0 = releasedState s child := by
    change {releasedState s child with regs := {(releasedState s child).regs with rsp := spillAddress s 6}} = _
    rw [← sp]
  have live : (releasedState s child).ms = none := released.2.live
  have image : ImageLoaded s.rip (releasedState s child).mem := released.2.image
  have saved (i : Nat) (hi : i < 6) :
      (releasedState s child).mem.readSize .q (spillAddress s (i+1)) = s.regs.get (spillRegister i) :=
    returned_saved_word entry run hi
  have link : (releasedState s child).mem.readSize .q s.regs.rsp = continuation s := by
    change child.mem.readSize .q s.regs.rsp = continuation s
    exact returned_return_slot entry run
  have done := finish entry live image saved link
  rw [zero] at done
  exact ((tested.1.append branch.1).append released.1).append done

theorem rejected_public_completion {ga gb : Grants} {a b ta tb : Cpu} {left right : EthLib.Networking.Enr.Enr}
    {ea eb : List Access} (entryA : Entry ga a left) (entryB : Entry gb b right)
    (same : PublicEq a b left right) (doneA : Completed a ta ea) (doneB : Completed b tb eb)
    (reject : (Discv5.ENREndpoint.reference (inputFields a)).1 = 0#64) :
    ea = eb := by
  obtain ⟨ua, runA, pathA⟩ := native_endpoint_events entryA
  obtain ⟨ub, runB, pathB⟩ := native_endpoint_events entryB
  have rejectB : (Discv5.ENREndpoint.reference (inputFields b)).1 = 0#64 := by
    rw [← public_endpoint_agrees entryA entryB same]
    exact reject
  have statusA := congrArg Prod.fst runA.2.2.2.2
  have statusB := congrArg Prod.fst runB.2.2.2.2
  rw [endpoint_fields entryA] at statusA
  rw [endpoint_fields entryB] at statusB
  have completeA := pathA.append (native_rejected_tail entryA runA (statusA.trans reject))
  have completeB := pathB.append (native_rejected_tail entryB runB (statusB.trans rejectB))
  rw [(doneA.1.completed_unique completeA doneA.2 rfl).2,
    (doneB.1.completed_unique completeB doneB.2 rfl).2,
    public_endpoint_events entryA entryB same]
  simp only [rejectedTail, same.pc, public_return_events same]

def equalResultEvents (s : Cpu) : List Access :=
  [event s.rip ⟨20, by decide⟩, event s.rip ⟨21, by decide⟩, event s.rip ⟨22, by decide⟩]

theorem equal_result_events {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites) :
    Replay initial.rip (continuation initial) final (equalResultEvents initial) (resultTest initial final) := by
  have ⟨a, ac⟩ := (equal_return_cursor entry run complete).moveAt (j := ⟨21, by decide⟩) entry .rcx .rax 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨21, by decide⟩ (resultMove initial final) at ac
  have ⟨b, bc⟩ := ac.zeroAt (j := ⟨22, by decide⟩) entry .rax 2 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨22, by decide⟩ (resultZero initial final) at bc
  have ⟨c, _, _⟩ := bc.testRegisterAt (j := ⟨23, by decide⟩) entry .rcx (by decide +kernel) (by decide +kernel)
  exact (a.append b).append c

theorem public_equal_phase {ga gb : Grants} {a b : Cpu} {left right : EthLib.Networking.Enr.Enr}
    (entryA : Entry ga a left) (entryB : Entry gb b right) (same : PublicEq a b left right)
    (accepted : (Discv5.ENREndpoint.reference (inputFields a)).1 ≠ 0#64) :
    ∃ ua ub ta tb sa sb events,
      Discv5.ENREndpoint.X86_64.Run (endpointCallState a) ua ∧
      Discv5.ENREndpoint.X86_64.Run (endpointCallState b) ub ∧
      Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState a ua) ta sa ∧
      Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState b ub) tb sb ∧
      Replay a.rip (continuation a) a events ta ∧ Replay b.rip (continuation b) b events tb ∧
      ta.regs.rax = tb.regs.rax := by
  obtain ⟨ua, runA, pathA⟩ := native_endpoint_events entryA
  obtain ⟨ub, runB, pathB⟩ := native_endpoint_events entryB
  have statusA := congrArg Prod.fst runA.2.2.2.2
  have statusB := congrArg Prod.fst runB.2.2.2.2
  rw [endpoint_fields entryA] at statusA
  rw [endpoint_fields entryB] at statusB
  have acceptedA : ua.regs.rax ≠ 0#64 := by
    change ua.regs.rax = _ at statusA
    rwa [statusA]
  have acceptedB : ub.regs.rax ≠ 0#64 := by
    change ub.regs.rax = _ at statusB
    rw [statusB]
    change (Discv5.ENREndpoint.reference (inputFields b)).1 ≠ 0#64
    rw [← public_endpoint_agrees entryA entryB same]
    exact accepted
  obtain ⟨ta, sa, _, doneA, _, _, semA, _, _⟩ := equal_completed entryA runA
  obtain ⟨tb, sb, _, doneB, _, _, semB, _, _⟩ := equal_completed entryB runB
  have subA := inline_equal_exact entryA (by rw [← (equal_call_registers entryA runA).2.2.2.2]; exact doneA.1)
  have subB := inline_equal_exact entryB (by rw [← (equal_call_registers entryB runB).2.2.2.2]; exact doneB.1)
  have fullA := (pathA.append (equal_prelude entryA runA acceptedA)).append subA
  have fullB := (pathB.append (equal_prelude entryB runB acceptedB)).append subB
  have prep : equalPrelude a = equalPrelude b := by simp only [equalPrelude, same.pc, same.sp, same.scratch]
  rw [← public_endpoint_events entryA entryB same, ← prep, ← public_equal_events entryA entryB same runA runB doneA doneB] at fullB
  refine ⟨ua, ub, ta, tb, sa, sb, _, runA, runB, doneA, doneB, fullA, fullB, ?_⟩
  rw [semA, semB, equal_reference_original entryA runA, equal_reference_original entryB runB]
  apply byte_equal_congr
  · intro i hi
    have eq := congrArg (fun id => idBytes id i) same.localId
    simpa only [view, node_id_at _ _ hi] using eq
  · intro i hi
    have eq := congrArg (fun id => idBytes id i) same.nodeId
    simpa only [decodedRecord, node_id_at _ _ hi] using eq

def selfTail (s : Cpu) : List Access :=
  equalResultEvents s ++ [event s.rip ⟨23, by decide⟩, event s.rip ⟨109, by decide⟩] ++ returnEvents s

theorem native_self_tail {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (self : final.regs.rax ≠ 0#64) :
    Replay initial.rip (continuation initial) final (selfTail initial) (finishState initial (selfReleasedState initial final)) := by
  have tested := equal_result_events entry run complete
  have branch := equal_decision entry run complete
  simp only [self] at branch
  have released := release_frame entry branch.2
  have sp : (selfReleasedState initial final).regs.rsp = spillAddress initial 6 := by
    change final.regs.rsp + 40#64 = _
    rw [equal_return_stack entry run complete]
    change (initial.regs.rsp - 88#64) + 40#64 = initial.regs.rsp - 48#64
    bv_decide
  have zero : afterPop initial (selfReleasedState initial final) 0 = selfReleasedState initial final := by
    change {selfReleasedState initial final with regs := {(selfReleasedState initial final).regs with
      rsp := spillAddress initial 6}} = _
    rw [← sp]
  have live : (selfReleasedState initial final).ms = none := released.2.live
  have image : ImageLoaded initial.rip (selfReleasedState initial final).mem := released.2.image
  have saved (i : Nat) (hi : i < 6) :
      (selfReleasedState initial final).mem.readSize .q (spillAddress initial (i+1)) = initial.regs.get (spillRegister i) := by
    change final.mem.readSize .q (spillAddress initial (i+1)) = _
    exact equal_saved_word entry run complete hi
  have link : (selfReleasedState initial final).mem.readSize .q initial.regs.rsp = continuation initial := by
    change final.mem.readSize .q initial.regs.rsp = continuation initial
    exact equal_caller_return entry run complete
  have done := finish entry live image saved link
  rw [zero] at done
  simpa only [selfTail, returnEvents, List.append_assoc] using ((tested.append branch.1).append released.1).append done

theorem self_public_completion {ga gb : Grants} {a b ua ub na nb : Cpu}
    {left right : EthLib.Networking.Enr.Enr} {sa sb : List (Fin 14)} {shared ea eb : List Access}
    (entryA : Entry ga a left) (entryB : Entry gb b right) (same : PublicEq a b left right)
    (runA : Discv5.ENREndpoint.X86_64.Run (endpointCallState a) ua)
    (runB : Discv5.ENREndpoint.X86_64.Run (endpointCallState b) ub)
    {ta tb : Cpu}
    (equalA : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState a ua) na sa)
    (equalB : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState b ub) nb sb)
    (pathA : Replay a.rip (continuation a) a shared na) (pathB : Replay b.rip (continuation b) b shared nb)
    (selfA : na.regs.rax ≠ 0#64) (selfB : nb.regs.rax ≠ 0#64)
    (doneA : Completed a ta ea) (doneB : Completed b tb eb) : ea = eb := by
  have fullA := pathA.append (native_self_tail entryA runA equalA selfA)
  have fullB := pathB.append (native_self_tail entryB runB equalB selfB)
  rw [(doneA.1.completed_unique fullA doneA.2 rfl).2, (doneB.1.completed_unique fullB doneB.2 rfl).2]
  simp only [selfTail, equalResultEvents, same.pc, public_return_events same]

def findPrelude (s : Cpu) : List Access :=
  equalResultEvents s ++
  [event s.rip ⟨23, by decide⟩, event s.rip ⟨24, by decide⟩, event s.rip ⟨25, by decide⟩,
   ⟨sitePC s.rip ⟨26, by decide⟩, 5, none, some (s.regs.rsp-96#64,8)⟩]

theorem find_prelude {g : Grants} {initial child final : Cpu} {sites : List (Fin 14)}
    (entry : Entry g initial enr) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState initial) child)
    (complete : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState initial child) final sites)
    (different : final.regs.rax = 0#64) :
    Replay initial.rip (continuation initial) final (findPrelude initial) (findCallState initial final) := by
  have tested := equal_result_events entry run complete
  have branch := equal_decision entry run complete
  simp only [different, if_pos] at branch
  have cursor : Cursor initial ⟨24, by decide⟩ (differentState initial final) := branch.2
  have ⟨a, ac⟩ := cursor.moveAt (j := ⟨25, by decide⟩) entry .rdi .r15 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨25, by decide⟩ (findArg1 initial final) at ac
  have ⟨b, bc⟩ := ac.moveAt (j := ⟨26, by decide⟩) entry .rsi .rbx 3 (by decide +kernel) (by decide +kernel)
  change Cursor initial ⟨26, by decide⟩ (findArg2 initial final) at bc
  have call := native_find_call entry run complete different
  have observed : observe (findArg2 initial final) (instructionAt ⟨26, by decide⟩) =
      ⟨sitePC initial.rip ⟨26, by decide⟩, 5, none, some (initial.regs.rsp-96#64,8)⟩ := by
    change (⟨(findArg2 initial final).rip, 5, none, some (final.regs.rsp-8#64,8)⟩ : Access) = _
    rw [bc.pc, equal_return_stack entry run complete, BitVec.sub_sub]
    rfl
  simpa only [findPrelude, observed, List.append_assoc] using ((((tested.append branch.1).append a).append b).append call)

theorem public_find_child {ga gb : Grants} {a b ua ub ta tb : Cpu}
    {left right : EthLib.Networking.Enr.Enr} {sa sb : List (Fin 14)}
    (entryA : Entry ga a left) (entryB : Entry gb b right) (same : PublicEq a b left right)
    (runA : Discv5.ENREndpoint.X86_64.Run (endpointCallState a) ua)
    (runB : Discv5.ENREndpoint.X86_64.Run (endpointCallState b) ub)
    (doneA : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState a ua) ta sa)
    (doneB : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState b ub) tb sb) :
    Discv5.NodeFind.X86_64.PublicEq (findCallState a ta) (findCallState b tb) := by
  have ra := find_call_registers entryA runA doneA
  have rb := find_call_registers entryB runB doneB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ra.2.2.2, rb.2.2.2, same.pc]
  · rw [ra.2.2.1, rb.2.2.1, same.sp]
  · rw [find_call_return, find_call_return, same.pc]
  · simp only [Discv5.NodeFind.X86_64.context, ra.1, rb.1, same.scratch]
  · simp only [Discv5.NodeFind.X86_64.needle, ra.2.1, rb.2.1, same.enrAddress]
  · rw [find_table_address entryA runA doneA, find_table_address entryB runB doneB]
    simp only [tableBase, same.stateAddress]
  · intro i within
    have fit : i < 442 := within
    have ma : (Discv5.NodeFind.X86_64.slotData (findCallState a ta) i).marker = ((view a).slots i).marker := by
      simp only [Discv5.NodeFind.X86_64.slotData, find_table_address entryA runA doneA, view, slotView]
      simpa [find_slot_address, slotAddress, view] using
        find_slot_original entryA runA doneA fit (j := 104) (by decide)
    have mb : (Discv5.NodeFind.X86_64.slotData (findCallState b tb) i).marker = ((view b).slots i).marker := by
      simp only [Discv5.NodeFind.X86_64.slotData, find_table_address entryB runB doneB, view, slotView]
      simpa [find_slot_address, slotAddress, view] using
        find_slot_original entryB runB doneB fit (j := 104) (by decide)
    rw [ma, mb, (same.slots i fit).marker]
  · unfold Discv5.NodeFind.reference
    rw [find_search_original entryA runA doneA 0 _ (by decide),
      find_search_original entryB runB doneB 0 _ (by decide)]
    exact public_find_agrees same

theorem public_find_phase {ga gb : Grants} {a b ua ub ta tb : Cpu}
    {left right : EthLib.Networking.Enr.Enr} {sa sb : List (Fin 14)}
    (entryA : Entry ga a left) (entryB : Entry gb b right) (same : PublicEq a b left right)
    (runA : Discv5.ENREndpoint.X86_64.Run (endpointCallState a) ua)
    (runB : Discv5.ENREndpoint.X86_64.Run (endpointCallState b) ub)
    (doneA : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState a ua) ta sa)
    (doneB : Discv5.Requirements.ByteEqual.X86_64.Completed (equalCallState b ub) tb sb)
    (differentA : ta.regs.rax = 0#64) (differentB : tb.regs.rax = 0#64) :
    ∃ ra rb ea eb events,
      Discv5.NodeFind.X86_64.Completed (findCallState a ta) ra ea ∧
      Discv5.NodeFind.X86_64.Completed (findCallState b tb) rb eb ∧
      Replay a.rip (continuation a) ta events ra ∧ Replay b.rip (continuation b) tb events rb ∧
      ra.regs.rax = rb.regs.rax := by
  obtain ⟨ra, ea, resultA, _, _, _, _, _⟩ := find_completed entryA runA doneA
  obtain ⟨rb, eb, resultB, _, _, _, _, _⟩ := find_completed entryB runB doneB
  have childA := find_actual_exact_granted entryA runA doneA resultA
  have childB := find_actual_exact_granted entryB runB doneB resultB
  have fullA := (find_prelude entryA runA doneA differentA).append childA.1
  have fullB := (find_prelude entryB runB doneB differentB).append childB.1
  have pub := public_find_child entryA entryB same runA runB doneA doneB
  have traceEq := X86_64.discv5_node_find.equal.publicTrace (findAuthority ga) (findAuthority gb)
    _ _ _ _ _ _ (find_entry entryA runA doneA) (find_entry entryB runB doneB) pub resultA resultB
  have prep : findPrelude a = findPrelude b := by simp only [findPrelude, equalResultEvents, same.pc, same.sp]
  rw [← prep, ← traceEq.1] at fullB
  refine ⟨ra, rb, ea, eb, _, resultA, resultB, fullA, fullB, ?_⟩
  rw [X86_64.discv5_node_find.equal.reference (findAuthority ga) _ _ _
      (find_entry entryA runA doneA) resultA,
    X86_64.discv5_node_find.equal.reference (findAuthority gb) _ _ _
      (find_entry entryB runB doneB) resultB]
  exact Discv5.NodeFind.X86_64.public_result pub

end Discv5.NodeAdd.X86_64
