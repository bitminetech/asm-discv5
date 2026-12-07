import Proofs.Discv5WakeupARM64Composition

namespace Discv5.Wakeup.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC write_permission slice_write)
open Discv5.Bucket.ARM64 (Access pushed setupTrace)

def expectedDeadline (s : State) : Address := earliest (pingTime s) (refreshTime s) (requests s)

def preCallTrace (s : State) : List Access :=
  setupTrace s ++ beforeActionTrace s.pc (pushed s 6)

theorem pre_call {actual : Nat} {s : State} (entry : Entry actual s) :
    ∃ t, Replay s.pc (continuation s) s (preCallTrace s) t ∧
      ActionView t (actionBoundary s) ∧ t.readReg64 .x1 = kind ∧
      t.readReg64 (.gpr 20) = expectedDeadline s ∧
      t.tpidrEl0 = s.tpidrEl0 ∧ t.symtab = s.symtab := by
  obtain ⟨reads, _, ping, refresh, requests⟩ := read_projection entry.frame entry.reads
  obtain ⟨after, replay, view, kindReg, deadline, tls, symbols⟩ := prepared_action entry.frame reads
  rw [ping, refresh, requests] at deadline
  exact ⟨after, replay, view, kindReg, deadline, tls, symbols⟩

theorem payload_grant {actual : Nat} {s a b : State} (view : ActionView a (actionBoundary s))
    (entry : Discv5.Action.ARM64.Entry actual a) (result : Discv5.Action.ARM64.Result a b)
    (perms : ∀ addr, b.mem.perm addr = a.mem.perm addr) (nonzero : b.readReg64 .x0 ≠ 0#64) :
    b.mem.canWrite (payloadAddress b) 8 = true ∧ Span (outputLoan s) (payloadAddress b) 8 := by
  open Discv5.Action.ARM64 in
  by_cases fit : size a ≤ available a
  · have eq : Action.reference (capacity a) (used a) (size a) (Discv5.Action.ARM64.kind a) = some _ :=
      Action.reference_fits fit
    unfold Result at result
    rw [eq] at result
    have addr : payloadAddress b = output a + 16#64 := congrArg (· + 16#64) result.1
    have sizeEq : size a = 24 := congrArg BitVec.toNat view.size
    have extent := capacity_success entry fit
    have output := allocated_output entry fit
    rw [sizeEq, entry.sizeHeader] at extent
    rw [addr]
    constructor
    · unfold Memory.canWrite
      rw [write_permission _ _ _ _ perms]
      unfold Discv5.Action.ARM64.output
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact slice_write a.mem (buffer a) actual (Action.bufferHeader + used a + 16) 8
        entry.bufferWritable (by omega)
    · rw [← view.loan]
      intro i inside
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact output (16+i) (by omega)
  · have eq : Action.reference (capacity a) (used a) (size a) (Discv5.Action.ARM64.kind a) = none :=
      Action.reference_short (Nat.lt_of_not_ge fit)
    unfold Result at result
    rw [eq] at result
    exact (nonzero result.1).elim

theorem complete_exists {actual : Nat} {s : State}
    (checked : CheckedAction) (entry : Entry actual s) :
    ∃ t trace a b,
      Completed s t trace ∧ Replay s.pc (continuation s) s trace.before a ∧
      ActionView a (actionBoundary s) ∧ a.readReg64 .x1 = kind ∧
      Discv5.Action.ARM64.Completed a b trace.action ∧
      Discv5.Action.ARM64.Result a b ∧
      t.pc = continuation s ∧ t.sp = s.sp ∧ t.status = .Running ∧ Nonvolatile s t ∧
      t.tpidrEl0 = s.tpidrEl0 ∧ t.symtab = s.symtab ∧
      t.mem = (afterPayload s.pc b).mem ∧ b.readReg64 (.gpr 20) = expectedDeadline s ∧
      trace.before = preCallTrace s ∧ trace.after = payloadTrace s.pc b ++ finishTrace s ∧
      trace.action.length ≤ 135 := by
  obtain ⟨a, before, view, kindReg, time, tls, symbols⟩ := pre_call entry
  have allowed := view.entry entry.action
  obtain ⟨b, trace, action, steps, _⟩ := checked.termination actual a allowed
  have size : Discv5.Action.ARM64.size a = 24 := congrArg BitVec.toNat view.size
  have bound : trace.length ≤ 135 := by rw [size] at steps; exact steps
  have result := checked.reference actual a b trace allowed action
  obtain ⟨pc, live, sp, saved⟩ := checked.abi actual a b trace allowed action
  have at32 : b.pc = sitePC s.pc 32 := pc.trans view.link
  have parentSP : b.sp = (stack s).base := sp.trans view.stack
  have deadline : b.readReg64 (.gpr 20) = expectedDeadline s :=
    (saved 20 (by decide) (by decide) (by decide) (by decide)).trans time
  have perms := (checked.memorySafety actual a b trace allowed action).2.2
  have safe := wrapper_after_action entry view
    (fun _ frame loan => result_keeps allowed result frame loan) perms
  have inside : ∀ i : Site, sitePC s.pc i ≠ continuation s := by
    intro i bad
    exact entry.frame.continuationOutside (bad ▸ site_inside entry.frame i)
  have cursor : Cursor s.pc (continuation s) 32 b := ⟨safe.loaded, live, at32, inside⟩
  have emittedGrant := payload_grant view allowed result perms
  have emitted := payload cursor (fun nonzero => (emittedGrant nonzero).1)
  have afterSafe := payload_frame entry safe (fun nonzero => (emittedGrant nonzero).2)
  let mid := afterPayload s.pc b
  have afterAt : AfterCursor s 34 mid := by
    refine ⟨?_, ?_, afterSafe, ?_⟩ <;> unfold mid afterPayload <;> split
    · rfl
    · rfl
    · exact live
    · exact live
    · exact parentSP
    · exact parentSP
  obtain ⟨t, restore, ret, finalSp, finalLive, finalMem, kept, finalTLS, finalSymbols⟩ := finish entry.frame afterAt
  have bEffects := checked.effects actual a b trace allowed action
  have midTLS : mid.tpidrEl0 = b.tpidrEl0 := by unfold mid afterPayload; split <;> rfl
  have midSymbols : mid.symtab = b.symtab := by unfold mid afterPayload; split <;> rfl
  let full : Transcript := ⟨preCallTrace s, trace, payloadTrace s.pc b ++ finishTrace s⟩
  exact ⟨t, full, a, b, .returned before view.pc view.link action (emitted.append restore) ret,
    before, view, kindReg, action, result, ret, finalSp, finalLive, kept,
    finalTLS.trans (midTLS.trans (bEffects.1.trans tls)),
    finalSymbols.trans (midSymbols.trans (bEffects.2.trans symbols)), finalMem, deadline, rfl, rfl, bound⟩

theorem completed_unique {actual : Nat} {s a b : State} {left right : Transcript}
    (checked : CheckedAction) (entry : Entry actual s)
    (one : Completed s a left) (two : Completed s b right) : a = b ∧ left = right := by
  obtain ⟨pre, canonical, view, _, _, _, _⟩ := pre_call entry
  have actionExit : BodyExit s (actionPC s.pc) := .inr (action_outside entry.below)
  cases one with
  | returned first firstPC firstLink firstAction tailA finalA =>
    cases two with
    | returned second secondPC secondLink secondAction tailB finalB =>
      obtain ⟨rfl, traceA⟩ := replay_unique entry.frame first canonical
        (firstPC.symm ▸ actionExit) (view.pc.symm ▸ actionExit)
      obtain ⟨rfl, traceB⟩ := replay_unique entry.frame second canonical
        (secondPC.symm ▸ actionExit) (view.pc.symm ▸ actionExit)
      have allowed := view.entry entry.action
      obtain ⟨_, _, _, _, unique⟩ := checked.termination actual _ allowed
      obtain ⟨aEq, aTrace⟩ := unique _ _ firstAction
      obtain ⟨bEq, bTrace⟩ := unique _ _ secondAction
      have sa := aEq.trans bEq.symm
      have sl := aTrace.trans bTrace.symm
      cases sa
      obtain ⟨same, ending⟩ := replay_unique entry.frame tailA tailB (.inl finalA) (.inl finalB)
      exact ⟨same, by congr 1; exact traceA.trans traceB.symm⟩

end Discv5.Wakeup.ARM64
