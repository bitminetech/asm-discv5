import Proofs.Discv5SetEndpointX86_64ShapeBounds

namespace Discv5.SetEndpoint.X86_64
open X86
set_option maxRecDepth 7000
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- A concrete native run with a checked invariant at every retired state. -/
inductive CheckedRun (base stop : Val) (P : Cpu → Prop) : Cpu → Nat → Cpu → Prop where
  | done (s : Cpu) (holds : P s) : CheckedRun base stop P s 0 s
  | next {s t u : Cpu} {n : Nat} (holds : P s) (running : s.rip ≠ stop)
      (step : NativeStep base s t) (rest : CheckedRun base stop P t n u) :
      CheckedRun base stop P s (n+1) u

theorem CheckedRun.start {base stop : Val} {P : Cpu → Prop} {s t : Cpu} {n : Nat}
    (run : CheckedRun base stop P s n t) : P s := by
  cases run with
  | done _ holds => exact holds
  | next holds => exact holds

theorem CheckedRun.append {base stop : Val} {P : Cpu → Prop} {s t u : Cpu} {n m : Nat}
    (one : CheckedRun base stop P s n t) (two : CheckedRun base stop P t m u) :
    CheckedRun base stop P s (n+m) u := by
  induction one with
  | done => simpa using two
  | next holds running step rest ih => simpa [Nat.succ_add] using CheckedRun.next holds running step (ih two)

theorem CheckedRun.prefix {base stop : Val} {P : Cpu → Prop} {s t u : Cpu} {n m : Nat}
    (full : CheckedRun base stop P s n t) (candidate : NativeRun base stop s m u)
    (finished : t.rip = stop) : P u := by
  induction full generalizing m u with
  | done _ holds =>
    cases candidate with
    | done => exact holds
    | next running _ _ => exact (running finished).elim
  | next holds running step rest ih =>
    cases candidate with
    | done => exact holds
    | next _ step' following =>
      have eq := step.deterministic step'
      cases eq
      exact ih following finished

def StackCondition (initial s : Cpu) : Prop :=
  (s.rip ≠ continuation initial → StackBound initial s) ∧
  (s.rip = continuation initial → s.regs.rsp = initial.regs.rsp + 8#64)

theorem wrapper_shape_condition {initial s : Cpu} (lower : 160 ≤ initial.regs.rsp.toNat)
    (entry : ∀ i : Site, sitePC initial.rip i ≠ continuation initial)
    (entryAway : entrySetTarget initial.rip ≠ continuation initial)
    (storeAway : storeBETarget initial.rip ≠ continuation initial)
    (shape : WrapperShape initial s) : StackCondition initial s := by
  cases shape with
  | caller i pc sp =>
    have bound := wrapper_shape_bound lower (WrapperShape.caller i pc sp)
    have away : s.rip ≠ continuation initial := pc ▸ entry i
    exact ⟨fun _ => bound.resolve_right (fun h => away h.1),fun h => (away h).elim⟩
  | entry pc sp =>
    have bound := wrapper_shape_bound lower (WrapperShape.entry pc sp)
    have away : s.rip ≠ continuation initial := pc ▸ entryAway
    exact ⟨fun _ => bound.resolve_right (fun h => away h.1),fun h => (away h).elim⟩
  | store pc sp =>
    have bound := wrapper_shape_bound lower (WrapperShape.store pc sp)
    have away : s.rip ≠ continuation initial := pc ▸ storeAway
    exact ⟨fun _ => bound.resolve_right (fun h => away h.1),fun h => (away h).elim⟩
  | returned pc sp => exact ⟨fun h => (h pc).elim,fun _ => sp⟩

end Discv5.SetEndpoint.X86_64
