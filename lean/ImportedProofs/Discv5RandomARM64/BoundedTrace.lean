import ImportedProofs.Discv5RandomARM64.ControlObservation
import ImportedProofs.Discv5RandomARM64.PrepareObservation
import ImportedProofs.Discv5RandomARM64.SHAObservation
import ImportedProofs.Discv5RandomARM64.CopyObservation
import ImportedProofs.Discv5RandomARM64.Schedule

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Discv5.Reseed.ARM64 (Word observation linear returned)

set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

structure Bounded (p : Program) (borrowed : BorrowScope) (s : State)
    (events : List InstructionObservation) (out : State) : Prop where
  run : Trace p s events out
  grants : ∀ e ∈ events, CallAccess borrowed (observedAccessEvent e)

theorem Bounded.append {p : Program} {borrowed : BorrowScope} {s mid out : State}
    {left right : List InstructionObservation} (head : Bounded p borrowed s left mid)
    (tail : Bounded p borrowed mid right out) : Bounded p borrowed s (left ++ right) out :=
  ⟨head.run.append tail.run, fun e h => (List.mem_append.mp h).elim (head.grants e) (tail.grants e)⟩

private theorem no_data_bound {base : Word} {borrowed : BorrowScope} {e : InstructionObservation}
    (valid : (wrapperImage base).Valid)
    (wrapper : ∀ p, (wrapperImage base).Contains p → borrowed.protected p)
    (n : Nat) (fit : n+4 ≤ 184) (pc : e.pc = base + BitVec.ofNat 64 n) (none : e.accesses = []) :
    CallAccess borrowed (observedAccessEvent e) := by
  apply observation_scope
  · intro i bound
    rw [pc,BitVec.add_assoc,← BitVec.ofNat_add]
    exact wrapper _ (caller_region_contains_offset (wrapperImage base) valid (n+i) (by
      change n+i < 184
      omega))
  · simp [none]

structure BodyBorrow (s : State) (borrowed : BorrowScope) : Prop where
  scratchWrite : ∀ p, (scratch s).Contains p → borrowed.exclusive p
  keyRead : ∀ p, (⟨keyAddress s,32⟩ : Region).Contains p → borrowed.protected p
  counterWrite : ∀ p, (counterRegion s).Contains p → borrowed.exclusive p
  outputWrite : ∀ p, (output s).Contains p → borrowed.exclusive p

theorem body_borrow_init (base sha copy : Word) (s : State) :
    BodyBorrow (loopStart s) (scope base sha copy s) := by
  have regs := loop_entry_registers s
  refine ⟨fun p h => .inl (scratch_inside s h), ?_, ?_, ?_⟩
  · intro p h
    exact .inl (.inl (by simpa only [keyAddress,regs.root,callerKeyRegion] using h))
  · intro p h
    exact .inr (.inl (by simpa only [counterRegion,counterAddress,regs.root,callerCounterRegion] using h))
  · intro p h
    exact .inr (.inr (by simpa only [output,remaining,regs.destination,regs.length,callerOutputRegion] using h))

theorem BodyBorrow.next {base : Word} {s mid : State} {borrowed : BorrowScope}
    (first : BodyBorrow s borrowed) (fit : (output s).Valid) (effect : BlockEffect base s mid) :
    BodyBorrow mid borrowed := by
  refine ⟨?_,?_,?_,fun p h => first.outputWrite p ((output_tail fit effect).2 p h)⟩
  · intro p h
    exact first.scratchWrite p (by simpa only [scratch,effect.stack] using h)
  · intro p h
    exact first.keyRead p (by simpa only [keyAddress,effect.root] using h)
  · intro p h
    exact first.counterWrite p (by simpa only [counterRegion,counterAddress,effect.root] using h)

private theorem guard_bounded {base sha copy : Word} {calls : BranchWords} {s : State}
    {borrowed : BorrowScope} (body : BodyAuthority base sha copy calls s)
    (wrapper : ∀ p, (wrapperImage base).Contains p → borrowed.protected p)
    (pc : s.pc = base + 44#64) :
    Bounded (program base calls) borrowed s
      [observation (base+44#64) (if s.readReg64 .x21 = 0#64 then base+152#64 else base+48#64) s.sp s.sp]
      (afterGuard s) := by
  refine ⟨by simpa only [guard_observation pc] using guard_trace pc body.live body.ownLoaded,?_⟩
  intro e member
  have eq := List.mem_singleton.mp member
  subst e
  exact no_data_bound body.ownValid wrapper 44 (by decide) rfl rfl

private theorem copy_args_bounds {base sp : Word} {borrowed : BorrowScope}
    (valid : (wrapperImage base).Valid)
    (wrapper : ∀ p, (wrapperImage base).Contains p → borrowed.protected p) :
    ∀ e ∈ copyArgObservations base sp, CallAccess borrowed (observedAccessEvent e) := by
  intro e member
  simp only [copyArgObservations,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl
  · exact no_data_bound valid wrapper 116 (by decide) rfl rfl
  · exact no_data_bound valid wrapper 120 (by decide) rfl rfl
  · exact no_data_bound valid wrapper 124 (by decide) rfl rfl
  · exact no_data_bound valid wrapper 128 (by decide) rfl rfl
  · exact no_data_bound valid wrapper 132 (by decide) rfl rfl
  · exact no_data_bound valid wrapper 136 (by decide) rfl rfl

private theorem resume_bounds {base sp : Word} {borrowed : BorrowScope}
    (valid : (wrapperImage base).Valid)
    (wrapper : ∀ p, (wrapperImage base).Contains p → borrowed.protected p) :
    ∀ e ∈ resumeObservations base sp, CallAccess borrowed (observedAccessEvent e) := by
  intro e member
  simp only [resumeObservations,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl
  · exact no_data_bound valid wrapper 144 (by decide) rfl rfl
  · exact no_data_bound valid wrapper 148 (by decide) rfl rfl

def iterationObservations (base sha copy : Word) (s : State) (digestTrace : List InstructionObservation)
    (copyTrace : List Discv5.Copy.ARM64.Observation) : List InstructionObservation :=
  [observation (base+44#64) (base+48#64) s.sp s.sp] ++
    (prepareObservations (base+48#64) s.sp (s.readReg64 .x19) ++
    ([observation (base+112#64) sha s.sp s.sp] ++
    (digestTrace ++ (copyArgObservations base s.sp ++ ([observation (base+140#64) copy s.sp s.sp] ++
    (copyObservations s.sp (base+144#64) copyTrace ++ resumeObservations base s.sp))))))

theorem iteration_bounded {base sha copy : Word} {calls : BranchWords} {s out : State}
    {fpcr : BitVec 32} {digestTrace : List InstructionObservation}
    {cpyTrace : List Discv5.Copy.ARM64.Observation} {borrowed : BorrowScope}
    (reloc : Relocations base sha copy calls) (body : BodyAuthority base sha copy calls s)
    (pc : s.pc = base + 44#64) (positive : s.readReg64 .x21 ≠ 0#64)
    (iteration : Iteration base sha copy calls s out (message s) fpcr digestTrace cpyTrace)
    (grants : BodyBorrow s borrowed)
    (wrapper : ∀ p, (wrapperImage base).Contains p → borrowed.protected p)
    (shaImage : ∀ p, (callerImage sha).Contains p → borrowed.protected p)
    (copyCode : ∀ p, (copyImage copy).Contains p → borrowed.protected p) :
    Bounded (program base calls) borrowed s (iterationObservations base sha copy s digestTrace cpyTrace) out := by
  let stage := afterGuard s
  have body' := body_after_guard body
  let key := body_key_access body'
  let counter := body_counter_access body'
  obtain ⟨⟨h,k,c⟩,loadedSHA⟩ := body_preparation_images body' key counter
  have startPC : stage.pc = base + 48#64 := by
    change s.pc + (if s.readReg64 .x21 = 0#64 then 108#64 else 4#64) = _
    rw [if_neg positive,pc,BitVec.add_assoc]
    rfl
  have guard := guard_bounded body wrapper pc
  rw [if_neg positive] at guard
  have prep := prepare_exact_trace startPC body'.live key counter body'.ownLoaded
  have atSHA := (prepare_steps startPC body'.live key counter body'.ownLoaded h k c).2
  have prepBound : Bounded (program base calls) borrowed stage
      (prepareObservations stage.pc stage.sp (stage.readReg64 .x19)) (prepared stage) := by
    refine ⟨prep,?_⟩
    intro e member
    rw [startPC] at member
    apply prepare_observation_bounds wrapper body.ownValid _ _ _ member
    · intro i hi
      apply grants.keyRead
      exact caller_region_contains_offset (⟨keyAddress s,32⟩ : Region) (key_region_valid body) i hi
    · intro i hi
      apply grants.scratchWrite
      exact stash_in_scratch s sha body.child
        (caller_region_contains_offset (stashed s) (stash_valid s sha body.child) i hi)
    · intro i hi
      apply grants.counterWrite
      exact caller_region_contains_offset (counterRegion s) body.child.validCounter i hi
  have callSHA : Trace (program base calls) (prepared stage)
      [instructionObservation (.bl (sha - (base + 112#64))) (prepared stage)] (shaInput s sha) :=
    call_trace (i := ⟨28,by decide⟩) atSHA ((prepared_registers stage key).status.trans body'.live) c
      reloc.shaRelocation
  have callSHABound : Bounded (program base calls) borrowed (prepared stage)
      [instructionObservation (.bl (sha - (base + 112#64))) (prepared stage)] (shaInput s sha) := by
    refine ⟨callSHA,?_⟩
    intro e member
    obtain rfl := List.mem_singleton.mp member
    rw [call_observation atSHA]
    exact no_data_bound body.ownValid wrapper 112 (by decide) rfl rfl
  obtain ⟨dig,cpy,called,ready,copied,rfl⟩ := iteration.child
  have digestRun := Trace.of_fetched (child_trace (base := base) (calls := calls) key counter body'.child
    body'.live loadedSHA called)
  have digestBound : Bounded (program base calls) borrowed _ _ _ :=
    ⟨digestRun,sha_observation_bounds key counter body'.child body'.live loadedSHA called shaImage grants.scratchWrite⟩
  have digestExit : dig.pc = base + 116#64 := by
    rw [called.returnAddress]
    change (prepared stage).pc + 4#64 = _
    rw [atSHA,BitVec.add_assoc]
    rfl
  have loadedAfterSHA := own_after_sha body' key counter called
  have args : Bounded (program base calls) borrowed _ _ _ :=
    ⟨copy_args_exact_trace digestExit called.running loadedAfterSHA,
      copy_args_bounds body.ownValid wrapper⟩
  have atCopy := (copy_args_steps digestExit loadedAfterSHA called.running).2
  have callCopy : Trace (program base calls) (copyArgs (selected dig))
      [instructionObservation (.bl (copy - (base + 140#64))) (copyArgs (selected dig))] (copyInput dig copy) :=
    call_trace (i := ⟨35,by decide⟩) atCopy called.running loadedAfterSHA reloc.copyRelocation
  have callCopyBound : Bounded (program base calls) borrowed (copyArgs (selected dig))
      [instructionObservation (.bl (copy - (base + 140#64))) (copyArgs (selected dig))] (copyInput dig copy) := by
    refine ⟨callCopy,?_⟩
    intro e member
    obtain rfl := List.mem_singleton.mp member
    rw [call_observation atCopy]
    exact no_data_bound body.ownValid wrapper 140 (by decide) rfl rfl
  have copyExit : cpy.pc = base + 144#64 := copied.2.1.trans (copy_continuation digestExit)
  have auth := copy_after_sha body' key counter loadedSHA called
  have regs := sha_registers key called
  have same : output dig = output s := by simp only [output,remaining,regs.destination,regs.remaining]; rfl
  have loadedAfterCopy := own_after_copy body.ownValid auth (same.symm ▸ body.outputWrapper)
    loadedAfterSHA ready copied
  have digestProtected (p : Word) (inside : (digest dig).Contains p) : borrowed.protected p := by
    apply Or.inr
    apply grants.scratchWrite
    apply digest_in_scratch s sha body.child
    have addr : digest dig = digest s := by simp only [digest,regs.stack]; rfl
    simpa only [addr] using inside
  obtain ⟨copyRun,copyBounds⟩ := copy_trace_bounded (calls := calls) auth ready copied copyCode
    digestProtected (fun p present => grants.outputWrite p (same ▸ present))
  have copyPath : Bounded (program base calls) borrowed _ _ _ := ⟨copyRun,copyBounds⟩
  have resume : Bounded (program base calls) borrowed _ _ _ :=
    ⟨resume_exact_trace copyExit loadedAfterCopy copied.2.2,resume_bounds body.ownValid wrapper⟩
  have stageSP : stage.sp = s.sp := rfl
  have stageRoot : stage.readReg64 .x19 = s.readReg64 .x19 := rfl
  have preparedSP : (prepared stage).sp = s.sp := (prepared_registers stage key).sp.trans stageSP
  have copiedSP : cpy.sp = s.sp := by
    have shape := (_root_.ARM64.discv5_copy.equal.abi _ _ _ ready copied).2
    exact (congrArg State.sp shape).trans ((copy_input_registers dig copy).stack.trans regs.stack)
  have argSP : (copyArgs (selected dig)).sp = s.sp := regs.stack
  rw [startPC,stageSP,stageRoot] at prepBound
  rw [call_observation atSHA,preparedSP] at callSHABound
  rw [regs.stack] at args
  rw [call_observation atCopy,argSP] at callCopyBound
  have copyRet : Discv5.Copy.ARM64.continuation (copyInput dig copy) = base + 144#64 := copy_continuation digestExit
  rw [regs.stack,copyRet] at copyPath
  rw [copiedSP] at resume
  exact guard.append (prepBound.append (callSHABound.append (digestBound.append (args.append
    (callCopyBound.append (copyPath.append resume))))))

inductive ObservedLoop (base sha copy : Word) (calls : BranchWords) (fpcr : BitVec 32) :
    State → List InstructionObservation → State → Prop where
  | zero {s} (empty : s.readReg64 .x21 = 0#64) :
    ObservedLoop base sha copy calls fpcr s [observation (base+44#64) (base+152#64) s.sp s.sp] (afterGuard s)
  | more {s mid out} {digestTrace copyTrace tail}
      (nonempty : s.readReg64 .x21 ≠ 0#64)
      (first : Iteration base sha copy calls s mid (message s) fpcr digestTrace copyTrace)
      (rest : ObservedLoop base sha copy calls fpcr mid tail out) :
    ObservedLoop base sha copy calls fpcr s (iterationObservations base sha copy s digestTrace copyTrace ++ tail) out

theorem LoopRun.bounded {base sha copy : Word} {calls : BranchWords} {fpcr : BitVec 32} {s out : State}
    {borrowed : BorrowScope}
    (path : LoopRun base sha copy calls fpcr s out) (reloc : Relocations base sha copy calls)
    (body : BodyAuthority base sha copy calls s) (pc : s.pc = base + 44#64)
    (grants : BodyBorrow s borrowed)
    (wrapper : ∀ p, (wrapperImage base).Contains p → borrowed.protected p)
    (shaImage : ∀ p, (callerImage sha).Contains p → borrowed.protected p)
    (copyCode : ∀ p, (copyImage copy).Contains p → borrowed.protected p) :
    ∃ events, Bounded (program base calls) borrowed s events out ∧
      ObservedLoop base sha copy calls fpcr s events out := by
  induction path with
  | zero empty _ =>
    exact ⟨_,by simpa only [empty, if_pos rfl] using guard_bounded body wrapper pc,.zero empty⟩
  | more positive first _ ih =>
    have effect := block_effect body first
    have head := iteration_bounded reloc body pc positive first grants wrapper shaImage copyCode
    obtain ⟨_,rest,observed⟩ := ih (next_body body effect) effect.pc (grants.next body.outputValid effect)
    exact ⟨_,head.append rest,.more positive first observed⟩

structure Certified (base sha copy : Word) (calls : BranchWords) (s out : State)
    (events : List InstructionObservation) (fpcr : BitVec 32) : Prop where
  serial : Serial base sha copy calls s out fpcr
  bounded : Bounded (program base calls) (scope base sha copy s) s events out
  observations : ∃ mid loopEvents, ObservedLoop base sha copy calls fpcr (loopStart s) loopEvents mid ∧
    out = returned mid ∧ events = entryObservations base s.sp ++ (loopEvents ++
      Discv5.Reseed.ARM64.exitTrace (base+152#64) (s.sp-192#64) (s.readReg64 .lr))

theorem Serial.bounded {base sha copy : Word} {calls : BranchWords} {s out : State} {fpcr : BitVec 32}
    (entry : Entry base sha copy calls s) (run : Serial base sha copy calls s out fpcr) :
    ∃ events, Certified base sha copy calls s out events fpcr := by
  obtain ⟨mid,loop,rfl⟩ := run.loop
  have body := loop_entry_authority entry
  have atStart := (initial_steps entry).2
  obtain ⟨goal,other,effect⟩ := finish_loop fpcr entry.relocated (loopStart s) body atStart
  have eq := loop.deterministic other
  subst goal
  have prefixPath : Bounded (program base calls) (scope base sha copy s) s _ (loopStart s) :=
    ⟨entry_exact_trace entry,fun _ h => entry_observation_bounds entry h⟩
  obtain ⟨_,iterations,observed⟩ := loop.bounded entry.relocated body atStart (body_borrow_init base sha copy s)
    (fun _ h => .inl (.inr (.inl h))) (fun _ h => .inl (.inr (.inr (.inl h))))
    (fun _ h => .inl (.inr (.inr (.inr h))))
  have returnPath : Bounded (program base calls) (scope base sha copy s) mid _ (returned mid) :=
    ⟨final_exact_trace entry effect run.returnedTo,fun _ h => exit_observation_bounds entry h⟩
  exact ⟨_,run,prefixPath.append (iterations.append returnPath),_,_,observed,rfl,rfl⟩

end Discv5.Random.ARM64
