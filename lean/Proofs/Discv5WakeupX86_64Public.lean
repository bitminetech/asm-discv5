import Proofs.Discv5WakeupX86_64Result

namespace Discv5.Wakeup.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (withGap spillAddress)
open Discv5.Action.X86_64 (buffer capacity used output available)

def activeFlag (r : Request) : Bool := decide (r.state ≠ 0#8)

def flagsTrace (base address : Address) : List Bool → List Access
  | [] => []
  | active :: rest => slotTrace base address (if active then 1 else 0) ++ flagsTrace base (address + 152) rest

theorem scan_from_flags (base address : Address) (mem : Mem) (n : Nat) :
    scanTrace base address mem n = flagsTrace base address ((requestsAt mem address n).map activeFlag) := by
  induction n generalizing address with
  | zero => rfl
  | succ n ih =>
    change slotTrace base address (requestAt mem address).state ++ scanTrace base (address+152) mem n =
      slotTrace base address (if activeFlag (requestAt mem address) then 1 else 0) ++
        flagsTrace base (address+152) ((requestsAt mem (address+152) n).map activeFlag)
    rw [ih]
    by_cases zero : (requestAt mem address).state = 0#8 <;> simp [slotTrace, activeFlag, zero]

structure SamePublic (s u : Cpu) : Prop where
  pc : s.rip = u.rip
  stack : s.regs.rsp = u.regs.rsp
  continuation : Wakeup.X86_64.continuation s = Wakeup.X86_64.continuation u
  scratch : s.regs.rdi = u.regs.rdi
  state : statePointer s = statePointer u
  refresh : (refreshTime s = 0#64) ↔ (refreshTime u = 0#64)
  active : (requests s).map activeFlag = (requests u).map activeFlag
  action : Discv5.Action.X86_64.SamePublic (actionBoundary s) (actionBoundary u)

theorem action_public_trans {a b c : Cpu}
    (ab : Discv5.Action.X86_64.SamePublic a b) (bc : Discv5.Action.X86_64.SamePublic b c) :
    Discv5.Action.X86_64.SamePublic a c :=
  ⟨ab.1.trans bc.1, ab.2.1.trans bc.2.1, ab.2.2.1.trans bc.2.2.1, ab.2.2.2.1.trans bc.2.2.2.1,
    ab.2.2.2.2.1.trans bc.2.2.2.2.1, ab.2.2.2.2.2.1.trans bc.2.2.2.2.2.1,
    ab.2.2.2.2.2.2.1.trans bc.2.2.2.2.2.2.1, ab.2.2.2.2.2.2.2.trans bc.2.2.2.2.2.2.2⟩

theorem action_public_symm {a b : Cpu} (h : Discv5.Action.X86_64.SamePublic a b) :
    Discv5.Action.X86_64.SamePublic b a :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.1.symm, h.2.2.2.1.symm, h.2.2.2.2.1.symm,
    h.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.symm⟩

theorem spill_trace_public {s u : Cpu} (same : SamePublic s u) (n : Nat) :
    spillTrace s n = spillTrace u n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [spillTrace, spillEvent, spillAddress, ih, same.pc, same.stack]

theorem pop_trace_public {s u : Cpu} (same : SamePublic s u) (n : Nat) :
    popTrace s n = popTrace u n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [popTrace, popEvent, spillAddress, ih, same.pc, same.stack]

theorem projected_records {g : Grants} {extent : Nat} {s : Cpu} (entry : Entry g extent s) :
    requests (withGap s) = requests s := by
  unfold requests requestBase
  rw [projected_state entry]
  exact projected_requests entry (i:=0) (n:=32) (by decide)

theorem pre_call_public {g h : Grants} {e f : Nat} {s u : Cpu}
    (left : Entry g e s) (right : Entry h f u) (same : SamePublic s u) :
    preCallTrace s = preCallTrace u := by
  have scratch : (withGap s).regs.rdi = (withGap u).regs.rdi := same.scratch
  have sp : (withGap s).regs.rsp = (withGap u).regs.rsp := by
    change spillAddress s 7 = spillAddress u 7
    simp [spillAddress, same.stack]
  have state : statePointer (withGap s) = statePointer (withGap u) :=
    (projected_state left).trans (same.state.trans (projected_state right).symm)
  have refresh : (refreshTime (withGap s) = 0#64) ↔ (refreshTime (withGap u) = 0#64) := by
    rw [(projected_timer_fields left).2, (projected_timer_fields right).2]
    exact same.refresh
  have initial : initialTrace u.rip (withGap s) = initialTrace u.rip (withGap u) := by
    unfold initialTrace
    rw [scratch, state]
    by_cases zero : refreshTime (withGap s) = 0#64
    · rw [if_pos zero, if_pos (refresh.mp zero)]
    · rw [if_neg zero, if_neg (fun h => zero (refresh.mpr h))]
  have slots : scanTrace u.rip (requestBase (withGap s)) (withGap s).mem 32 =
      scanTrace u.rip (requestBase (withGap u)) (withGap u).mem 32 := by
    rw [scan_from_flags, scan_from_flags]
    change flagsTrace _ _ ((requests (withGap s)).map activeFlag) =
      flagsTrace _ _ ((requests (withGap u)).map activeFlag)
    rw [projected_records left, projected_records right, same.active]
    unfold requestBase
    rw [state]
  unfold preCallTrace beforeActionTrace
  rw [spill_trace_public same, same.pc, initial, sp, slots]

theorem run_public {g h : Grants} {e f : Nat} {s u t v : Cpu} {trace other : Transcript}
    (checked : CheckedAction) (left : Entry g e s) (right : Entry h f u) (same : SamePublic s u)
    (a : Run s t trace) (b : Run u v other) : trace = other ∧ t.regs.rax = v.regs.rax := by
  have act := action_public_trans a.atCall.samePublic (action_public_trans same.action (action_public_symm b.atCall.samePublic))
  obtain ⟨inner, ptr⟩ := checked.disclosure g h e f _ _ _ _ _ _
    (a.atCall.entry left.action) (b.atCall.entry right.action) act a.action b.action
  have pre := a.first.trans ((pre_call_public left right same).trans b.first.symm)
  have post : trace.after = other.after := by
    rw [a.last, b.last]
    simp only [payloadTrace, payloadAddress, returnTrace, pop_trace_public same, same.pc, same.stack, ptr]
  have sameTrace : trace = other := by
    cases trace
    cases other
    cases pre
    cases inner
    cases post
    rfl
  exact ⟨sameTrace, a.outputReg.trans (ptr.trans b.outputReg.symm)⟩

end Discv5.Wakeup.X86_64
