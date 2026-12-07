import Requirements.Discv5WakeupARM64

namespace Discv5.Wakeup.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access)

private theorem scan_bound (base address : Address) (mem : Memory) (n : Nat) :
    (scanTrace base address mem n).length ≤ 8*n := by
  induction n generalizing address with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have after := ih (address+152)
    have block : (slotTrace base address (decide ((requestAt mem address).state ≠ 0#8))).length ≤ 8 := by
      unfold slotTrace
      split <;> simp [activeSlotTrace, advanceSlotTrace]
    rw [scanTrace, List.length_append]
    omega

private theorem save_length (s : State) (n : Nat) :
    (Discv5.Bucket.ARM64.saveTrace s n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Discv5.Bucket.ARM64.saveTrace, ih]

private theorem restore_length (s : State) (n : Nat) :
    (restoreTrace s n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [restoreTrace, ih]

theorem before_bound (s : State) : (preCallTrace s).length ≤ 280 := by
  unfold preCallTrace beforeActionTrace
  have prologue : (Discv5.Bucket.ARM64.setupTrace s).length = 7 := by
    simp [Discv5.Bucket.ARM64.setupTrace, save_length]
  have reads (base scratch state refresh : Address) :
      (initialReadTrace base scratch state refresh).length ≤ 7 := by
    unfold initialReadTrace
    split <;> simp
  simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, prologue]
  have first := reads s.pc ((Discv5.Bucket.ARM64.pushed s 6).readReg64 .x0)
    (statePointer (Discv5.Bucket.ARM64.pushed s 6)) (refreshTime (Discv5.Bucket.ARM64.pushed s 6))
  have scan := scan_bound s.pc (statePointer (Discv5.Bucket.ARM64.pushed s 6) + requestOffset)
    (Discv5.Bucket.ARM64.pushed s 6).mem 32
  omega

theorem after_bound (s b : State) : (payloadTrace s.pc b ++ finishTrace s).length ≤ 9 := by
  have part : (payloadTrace s.pc b).length ≤ 2 := by
    unfold payloadTrace
    split <;> simp
  simp only [finishTrace, List.length_append, List.length_cons, List.length_nil, restore_length]
  omega

theorem completed_facts {actual : Nat} {s t : State} {trace : Transcript} (checked : CheckedAction)
    (entry : Entry actual s) (completed : Completed s t trace) :
    Result s t ∧ ABIPreserved s t ∧ Safe s t trace ∧ trace.length ≤ 424 ∧
      t.tpidrEl0 = s.tpidrEl0 ∧ t.symtab = s.symtab := by
  obtain ⟨u, log, a, b, run, _, view, kindReg, called, action, pc, sp, live, saves, tls, symbols, mem, deadline,
    before, after, size⟩ := complete_exists checked entry
  obtain ⟨rfl,rfl⟩ := completed_unique checked entry completed run
  have ⟨bodySafe, childSafe, perms⟩ := checked.memorySafety actual a b trace.action (view.entry entry.action) called
  have originalPerm (addr : Address) : b.mem.perm addr = s.mem.perm addr :=
    (perms addr).trans (action_permissions view addr)
  refine ⟨complete_result entry view kindReg action mem deadline, ⟨live,pc,sp,saves⟩, ?_, ?_, tls, symbols⟩
  · refine ⟨?_, ⟨a,b,view,called,bodySafe,childSafe⟩, ?_⟩
    · intro e member
      unfold Transcript.body at member
      rw [before, after] at member
      exact (List.mem_append.mp member).elim (before_granted entry e)
        (after_granted entry view action perms e)
    · intro addr
      rw [mem, afterPayload]
      split
      · exact originalPerm addr
      · change (b.mem.write64 _ _).perm addr = _
        rw [Discv5.Bucket.ARM64.write64_bytes, Discv5.Copy.ARM64.writeBytes_perm]
        exact originalPerm addr
  · unfold Transcript.length Transcript.body
    rw [List.length_append, before, after]
    have pre := before_bound s
    have post := after_bound s b
    omega

theorem ActionView.protected {s a : State} (view : ActionView a (actionBoundary s)) :
    Discv5.Action.ARM64.Protected a = Discv5.Action.ARM64.Protected (actionBoundary s) := by
  unfold Discv5.Action.ARM64.Protected Discv5.Action.ARM64.callerCode Discv5.Action.ARM64.calleeCode
  have scratch : Discv5.Action.ARM64.scratchLoan a = Discv5.Action.ARM64.scratchLoan (actionBoundary s) :=
    congrArg (fun p => Region.mk (p + 16#64) 8) view.scratch
  rw [view.frame, view.loan, scratch, view.pc]
  rfl

theorem protect_footprint {actual : Nat} {s t : State} {trace : Transcript} (checked : CheckedAction)
    (entry : Entry actual s) (completed : Completed s t trace) (p : Address)
    (footprint : Footprint s trace p) : Protected s p := by
  have safe := (completed_facts checked entry completed).2.2.1
  rcases footprint with wrapper | nested | linked
  · obtain ⟨e, used, fetch | data⟩ := wrapper
    · obtain ⟨i, hi, rfl⟩ := fetch
      exact .inl ((safe.1 e used).2.1 i hi)
    · obtain ⟨a, w, read | write, i, hi, rfl⟩ := data
      · rcases ((safe.1 e used).2.2.1 a w read).2 with stack | scratch | state
        · exact .inr (.inl (stack i hi))
        · exact .inr (.inr (.inl (scratch i hi)))
        · exact .inr (.inr (.inr (.inl (state i hi))))
      · rcases ((safe.1 e used).2.2.2 a w write).2 with stack | output
        · exact .inr (.inl (stack i hi))
        · exact .inr (.inr (.inr (.inr (.inl (.inr (.inr (.inr (.inr (output i hi)))))))))
  · obtain ⟨a,b,view,called,_,_⟩ := safe.2.1
    have same : Discv5.Action.ARM64.Footprint (actionBoundary s) trace.action p =
        Discv5.Action.ARM64.Footprint a trace.action p := by
      unfold Discv5.Action.ARM64.Footprint Discv5.Action.ARM64.continuation
      rw [view.link]
    have result := checked.concurrency.1 actual a b trace.action (view.entry entry.action) called p (same ▸ nested)
    rcases result with contained | ret
    · exact .inr (.inr (.inr (.inr (.inl (by simpa only [view.protected] using contained)))))
    · have atResume : p = Discv5.Action.ARM64.continuation (actionBoundary s) := ret.trans view.link
      exact .inl (atResume.symm ▸ site_inside entry.frame 32)
  · exact .inr (.inr (.inr (.inr (.inr linked))))

theorem observe_result {s t : State} (h : Result s t) :
    recordObservation s t = advertisedRecord (expected s) := by
  unfold recordObservation advertisedRecord Result at *
  cases shape : expected s with
  | none => rfl
  | some record =>
    rw [shape] at h
    dsimp only [Option.map]
    have head : (fun i : Fin Action.actionHeader =>
        t.mem.read8 (Discv5.Action.ARM64.output (actionBoundary s) + BitVec.ofNat 64 i.val)) =
        fun i => record.reservation.byte i.val :=
      funext (fun i => h.2.1 i.val i.isLt)
    rw [h.1, h.2.2.1, head]

theorem first_return {actual : Nat} {s t : State} {trace : Transcript} (checked : CheckedAction)
    (entry : Entry actual s) (returned : Completed s t trace) : FirstReturn s trace := by
  obtain ⟨wrap, ⟨a, b, view, _, body, child⟩, _⟩ := (completed_facts checked entry returned).2.2.1
  have left : Discv5.Action.ARM64.callerCode a =
      Discv5.Action.ARM64.callerCode (actionBoundary s) := by
    unfold Discv5.Action.ARM64.callerCode
    rw [view.pc]
  have right : Discv5.Action.ARM64.calleeCode a =
      Discv5.Action.ARM64.calleeCode (actionBoundary s) := by
    unfold Discv5.Action.ARM64.calleeCode
    rw [view.pc]
  refine ⟨?_, ?_, ?_⟩
  · intro e member stop
    have inside := (wrap e member).2.1 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, stop] at inside
    exact entry.frame.continuationOutside inside
  · intro e member stop
    have inside := (body e member).2.1 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, stop, left] at inside
    exact entry.continuationOutsideNested.1 inside
  · intro e member stop
    have inside := (child e member).2.1 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, stop, right] at inside
    exact entry.continuationOutsideNested.2 inside

theorem prove (action : CheckedAction) : Equal requirements where
  reference := fun _ _ _ _ entry returned => (completed_facts action entry returned).1
  abi := fun _ _ _ _ entry returned => (completed_facts action entry returned).2.1
  memorySafety := fun _ _ _ _ entry returned => (completed_facts action entry returned).2.2.1
  termination := by
    intro actual s entry
    obtain ⟨t, trace, _, _, complete, _⟩ := complete_exists action entry
    exact ⟨t, trace, complete, (completed_facts action entry complete).2.2.2.1, first_return action entry complete,
      fun _ _ other => completed_unique action entry other complete⟩
  concurrency := by
    intro _ _ _ _ _ entry completed peers address within used
    exact peers address used (protect_footprint action entry completed address within)
  publicTrace := fun _ _ _ _ _ _ _ => public_trace action
  disclosure := by
    intro _ _ _ _ _ _ _ left right same output complete complete'
    have result := observe_result (completed_facts action left complete).1
    have result' := observe_result (completed_facts action right complete').1
    exact ⟨public_trace action left right same complete complete',
      result.trans ((congrArg advertisedRecord output).trans result'.symm)⟩
  timing := by
    intro wrapper nested _ _ _ _ _ _ _ left right same complete complete'
    exact congrArg (Cost wrapper nested) (public_trace action left right same complete complete')
  effects := fun _ _ _ _ entry returned => (completed_facts action entry returned).2.2.2.2

end Discv5.Wakeup.ARM64
