import Proofs.Discv5WakeupX86_64Composition

namespace Discv5.Wakeup.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)

theorem action_inside {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    (Discv5.Action.X86_64.callerCode (actionBoundary s)).Contains (actionPC s.rip) := by
  simpa using offset_in entry.action.callerValid (i := 0) (by change 0 < 100; decide)

theorem action_canonical {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    canonical (actionPC s.rip) = true :=
  (entry.action.codeGrant _ (.inl (action_inside entry))).2

theorem action_outside {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    ¬ (callerCode s).Contains (actionPC s.rip) := by
  have low := entry.codeBelow
  have nat : (actionPC s.rip).toNat = s.rip.toNat - 10784 := BitVec.toNat_sub_of_le low
  intro inside
  have le : s.rip.toNat ≤ (actionPC s.rip).toNat := inside.1
  rw [nat] at le
  omega

theorem fetched_inside {s u : Cpu} (entry : FrameEntry s)
    {ins : Instr} (found : fetch s.rip u = some ins) : (callerCode s).Contains u.rip := by
  let off := (u.rip - s.rip).toNat
  have listed : off ∈ offsets := by
    by_cases inRange : off ∈ offsets
    · exact inRange
    · change (if off ∈ offsets then _ else _) = _ at found
      simp only [if_neg inRange, reduceCtorEq] at found
  have small : ∀ x ∈ offsets, x < 133 := by decide +kernel
  have range := offset_in entry.codeValid (small off listed)
  have pc : s.rip + BitVec.ofNat 64 off = u.rip := by
    change s.rip + BitVec.ofNat 64 (u.rip - s.rip).toNat = u.rip
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  exact pc ▸ range

theorem Replay.unique {s u t v : Cpu} {a b : List Access} (entry : FrameEntry s)
    (first : Replay s.rip (continuation s) u a t) (second : Replay s.rip (continuation s) u b v)
    (left : ¬ (callerCode s).Contains t.rip) (right : ¬ (callerCode s).Contains v.rip) :
    t = v ∧ a = b := by
  induction first generalizing b v with
  | done =>
    cases second with
    | done => exact ⟨rfl, rfl⟩
    | next _ _ fetch _ => exact (left (fetched_inside entry fetch)).elim
  | next _ _ fetch _ ih =>
    cases second with
    | done => exact (right (fetched_inside entry fetch)).elim
    | next _ _ also rest =>
      have same := Option.some.inj (fetch.symm.trans also)
      subst_vars
      obtain ⟨cpu, trace⟩ := ih rest left right
      exact ⟨cpu, congrArg (_ :: ·) trace⟩

theorem completed_unique {g : Grants} {extent : Nat} {s t v : Cpu} {trace other : Transcript}
    (checked : CheckedAction) (entry : Entry g extent s)
    (one : Completed s t trace) (two : Completed s v other) : t = v ∧ trace = other := by
  obtain ⟨a, before, view, _, _, _⟩ := pre_call entry.frame (site_canonical entry) (action_canonical entry)
  have actionOut := action_outside entry
  cases one with
  | returned first firstPC _ firstAction tailA finalA =>
    cases two with
    | returned second secondPC _ secondAction tailB finalB =>
      obtain ⟨rfl, traceA⟩ := Replay.unique entry.frame first before
        (firstPC.symm ▸ actionOut) (view.ip.symm ▸ actionOut)
      obtain ⟨rfl, traceB⟩ := Replay.unique entry.frame second before
        (secondPC.symm ▸ actionOut) (view.ip.symm ▸ actionOut)
      obtain ⟨_, _, _, _, unique⟩ := checked.termination g extent _ (view.entry entry.action)
      obtain ⟨aEq, aTrace⟩ := unique _ _ firstAction
      obtain ⟨bEq, bTrace⟩ := unique _ _ secondAction
      have sameAction := aEq.trans bEq.symm
      cases sameAction
      obtain ⟨same, ending⟩ := Replay.unique entry.frame tailA tailB
        (finalA.symm ▸ entry.frame.returnOutside) (finalB.symm ▸ entry.frame.returnOutside)
      exact ⟨same, by rw [traceA, traceB, aTrace, bTrace, ending]⟩

structure Run (s t : Cpu) (events : Transcript) where
  callState : Cpu
  actionResult : Cpu
  atCall : ActionView callState (actionBoundary s)
  kindReg : callState.regs.rsi = kind
  action : Discv5.Action.X86_64.Completed callState actionResult events.action
  result : Discv5.Action.X86_64.Result callState actionResult
  deadline : actionResult.regs.rbp = expectedDeadline s
  completed : Completed s t events
  returnPC : t.rip = continuation s
  returnSP : t.regs.rsp = s.regs.rsp + 8#64
  running : t.ms = none
  nonvolatile : ∀ r : GPR, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] → t.regs.get r = s.regs.get r
  outputReg : t.regs.rax = actionResult.regs.rax
  memory : t.mem = if actionResult.regs.rax = 0#64 then actionResult.mem else
    actionResult.mem.writeSize .q (payloadAddress actionResult) actionResult.regs.rbp
  system : SystemPreserved s t
  first : events.before = preCallTrace s
  last : events.after = payloadTrace s.rip actionResult ++ returnTrace s
  nestedBound : events.action.length ≤ 64

end Discv5.Wakeup.X86_64
