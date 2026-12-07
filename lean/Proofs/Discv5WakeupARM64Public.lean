import Proofs.Discv5WakeupARM64Result

namespace Discv5.Wakeup.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC)
open Discv5.Bucket.ARM64 (Access pushed setupTrace)

def activeFlag (r : Request) : Bool := decide (r.state ≠ 0#8)

def flagsTrace (base address : Address) : List Bool → List Access
  | [] => []
  | flag :: rest => slotTrace base address flag ++ flagsTrace base (address + 152) rest

theorem scan_from_flags (base address : Address) (memory : Memory) (n : Nat) :
    scanTrace base address memory n = flagsTrace base address ((requestsAt memory address n).map activeFlag) := by
  induction n generalizing address with
  | zero => rfl
  | succ n ih =>
    simp only [scanTrace, flagsTrace, requestsAt, List.map_cons, activeFlag, ih]

structure SamePublic (s u : State) : Prop where
  pc : s.pc = u.pc
  stack : s.sp = u.sp
  continuation : Wakeup.ARM64.continuation s = Wakeup.ARM64.continuation u
  scratch : s.readReg64 .x0 = u.readReg64 .x0
  state : statePointer s = statePointer u
  refresh : (refreshTime s = 0#64) ↔ (refreshTime u = 0#64)
  active : (requests s).map activeFlag = (requests u).map activeFlag
  action : Discv5.Action.ARM64.SamePublic (actionBoundary s) (actionBoundary u)

theorem ActionView.samePublic {s a : State} (view : ActionView a (actionBoundary s)) :
    Discv5.Action.ARM64.SamePublic a (actionBoundary s) := by
  obtain ⟨capacity, used, _, _⟩ := view.values
  have scratch : Discv5.Action.ARM64.scratchField a = Discv5.Action.ARM64.scratchField (actionBoundary s) :=
    congrArg (· + 16#64) view.scratch
  have buffer : Discv5.Action.ARM64.buffer a = Discv5.Action.ARM64.buffer (actionBoundary s) := by
    unfold Discv5.Action.ARM64.buffer
    rw [view.mem, scratch]
  exact ⟨view.pc, view.stack, view.link, scratch, buffer, capacity, used, congrArg BitVec.toNat view.size⟩

theorem action_public_trans {a b c : State}
    (ab : Discv5.Action.ARM64.SamePublic a b) (bc : Discv5.Action.ARM64.SamePublic b c) :
    Discv5.Action.ARM64.SamePublic a c :=
  ⟨ab.1.trans bc.1, ab.2.1.trans bc.2.1, ab.2.2.1.trans bc.2.2.1, ab.2.2.2.1.trans bc.2.2.2.1,
    ab.2.2.2.2.1.trans bc.2.2.2.2.1, ab.2.2.2.2.2.1.trans bc.2.2.2.2.2.1,
    ab.2.2.2.2.2.2.1.trans bc.2.2.2.2.2.2.1, ab.2.2.2.2.2.2.2.trans bc.2.2.2.2.2.2.2⟩

theorem action_public_symm {a b : State} (h : Discv5.Action.ARM64.SamePublic a b) :
    Discv5.Action.ARM64.SamePublic b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm,
    h.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.symm⟩

private theorem save_trace_public {s u : State} (pc : s.pc = u.pc) (sp : s.sp = u.sp) (n : Nat) :
    Discv5.Bucket.ARM64.saveTrace s n = Discv5.Bucket.ARM64.saveTrace u n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Discv5.Bucket.ARM64.saveTrace, ih, pc, sp, Discv5.Bucket.ARM64.stack]

theorem pre_call_public {actual : Nat} {s u : State} (a : Entry actual s) (b : Entry actual u) (same : SamePublic s u) :
    preCallTrace s = preCallTrace u := by
  obtain ⟨_, fst, _, rf, slots⟩ := read_projection a.frame a.reads
  obtain ⟨_, snd, _, ru, slots'⟩ := read_projection b.frame b.reads
  have saved : setupTrace s = setupTrace u := by
    simp [setupTrace, same.pc, same.stack, Discv5.Bucket.ARM64.stack, save_trace_public same.pc same.stack]
  unfold preCallTrace beforeActionTrace
  rw [saved, fst, snd, rf, ru]
  have scratch : (pushed s 6).readReg64 .x0 = (pushed u 6).readReg64 .x0 := same.scratch
  rw [scratch, same.pc, same.state]
  have equalInitial : initialReadTrace u.pc ((pushed u 6).readReg64 .x0) (statePointer u) (refreshTime s) =
      initialReadTrace u.pc ((pushed u 6).readReg64 .x0) (statePointer u) (refreshTime u) := by
    unfold initialReadTrace
    by_cases zero : refreshTime s = 0#64
    · rw [if_pos zero, if_pos (same.refresh.mp zero)]
    · rw [if_neg zero, if_neg (fun h => zero (same.refresh.mpr h))]
  rw [equalInitial, scan_from_flags, scan_from_flags]
  have both : (requestsAt (pushed s 6).mem (statePointer u + requestOffset) 32).map activeFlag =
      (requestsAt (pushed u 6).mem (statePointer u + requestOffset) 32).map activeFlag := by
    have left : requestsAt (pushed s 6).mem (statePointer u + requestOffset) 32 = requests s := by
      rw [← same.state, ← fst]
      exact slots
    have right : requestsAt (pushed u 6).mem (statePointer u + requestOffset) 32 = requests u := by
      rw [← snd]
      exact slots'
    rw [left, right]
    exact same.active
  rw [both]

theorem returned_pointer {a b : State} (result : Discv5.Action.ARM64.Result a b) :
    b.readReg64 .x0 =
      if Discv5.Action.ARM64.size a ≤ Discv5.Action.ARM64.available a then Discv5.Action.ARM64.output a else 0#64 := by
  unfold Discv5.Action.ARM64.Result Action.reference at result
  unfold Discv5.Action.ARM64.available
  split
  · rename_i fits
    rw [if_pos fits] at result
    exact result.1
  · rename_i short
    rw [if_neg short] at result
    exact result.1

private theorem restore_trace_public {s u : State} (pc : s.pc = u.pc) (sp : s.sp = u.sp) (n : Nat) :
    restoreTrace s n = restoreTrace u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [restoreTrace, ih, restoreEvent, stack, Discv5.Bucket.ARM64.stack, pc, sp]

theorem after_call_public {s u a b c d : State} (same : SamePublic s u)
    (left : ActionView a (actionBoundary s)) (right : ActionView c (actionBoundary u))
    (first : Discv5.Action.ARM64.Result a b) (second : Discv5.Action.ARM64.Result c d) :
    payloadTrace s.pc b ++ finishTrace s = payloadTrace u.pc d ++ finishTrace u := by
  open Discv5.Action.ARM64 in
  have act := action_public_trans left.samePublic (action_public_trans same.action (action_public_symm right.samePublic))
  have usedEq : used a = used c := act.2.2.2.2.2.2.1
  have outputEq : output a = output c := by unfold output; rw [usedEq, act.2.2.2.2.1]
  have availEq : available a = available c := by unfold available; rw [usedEq, act.2.2.2.2.2.1]
  have ptr : b.readReg64 .x0 = d.readReg64 .x0 := by
    rw [returned_pointer first, returned_pointer second, availEq, outputEq, act.2.2.2.2.2.2.2]
  simp only [payloadTrace, payloadAddress, finishTrace, same.pc, same.stack, ptr, stack,
    Discv5.Bucket.ARM64.stack, restore_trace_public same.pc same.stack]

theorem public_trace {actual : Nat} {s u t v : State} {trace other : Transcript}
    (checked : CheckedAction) (left : Entry actual s) (right : Entry actual u) (same : SamePublic s u)
    (completed : Completed s t trace) (completed' : Completed u v other) : trace = other := by
  obtain ⟨t₀, tr₀, a, b, run, _, av, _, first, result, _, _, _, _, _, _, _, _, before, after, _⟩ :=
    complete_exists checked left
  obtain ⟨t₁, tr₁, c, d, run', _, cv, _, second, result', _, _, _, _, _, _, _, _, before', after', _⟩ :=
    complete_exists checked right
  have e0 := (completed_unique checked left completed run).2
  have e1 := (completed_unique checked right completed' run').2
  have sameAction := action_public_trans av.samePublic (action_public_trans same.action (action_public_symm cv.samePublic))
  have act := checked.publicTrace actual a c b d tr₀.action tr₁.action (av.entry left.action) (cv.entry right.action)
    sameAction first second
  have pre := before.trans ((pre_call_public left right same).trans before'.symm)
  have post := after.trans ((after_call_public same av cv result result').trans after'.symm)
  have agrees : tr₀ = tr₁ := by
    cases tr₀
    cases tr₁
    cases pre
    cases act
    cases post
    rfl
  exact e0.trans (agrees.trans e1.symm)

end Discv5.Wakeup.ARM64
