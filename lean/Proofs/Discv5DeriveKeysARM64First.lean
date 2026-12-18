import Proofs.Discv5DeriveKeysARM64Schedule

namespace Discv5.DeriveKeys.ARM64

open Arm64
open Crypto.ARM64.Imported

theorem FetchedTrace.beforeReturn {p : Program} {s t : State} {events : List InstructionObservation}
    (run : FetchedTrace p s events t) (returnAddress : BitVec 64)
    (away : ∀ event ∈ events, event.pc ≠ returnAddress) :
    StepsUntil p (fun current => current.pc = returnAddress) s t := by
  induction run with
  | nil => exact .refl _
  | @cons first last instruction rest _ running fetched later ih =>
    exact .step (away _ List.mem_cons_self) (.exec running fetched)
      (ih fun event present => away event (List.mem_cons_of_mem _ present))

private theorem wrapper_no_hooks (base : BitVec 64) (layout : LinkLayout) (pc : BitVec 64) :
    (program base layout).externAt? pc = none := rfl

private theorem step_deterministic {base : BitVec 64} {layout : LinkLayout} {s t u : State}
    (left : Step (program base layout) s t) (right : Step (program base layout) s u) : t = u := by
  cases left <;> cases right <;> simp_all [wrapper_no_hooks]

theorem firstReturn_unique {base link : BitVec 64} {layout : LinkLayout} {s t u : State}
    (left : StepsUntil (program base layout) (fun x => x.pc = link) s t) (atLeft : t.pc = link)
    (right : StepsUntil (program base layout) (fun x => x.pc = link) s u) (atRight : u.pc = link) :
    t = u := by
  induction left generalizing u with
  | refl =>
    cases right with
    | refl => rfl
    | step before _ _ => exact (before atLeft).elim
  | step before head tail ih =>
    cases right with
    | refl => exact (before atRight).elim
    | step _ next rest =>
      cases step_deterministic head next
      exact ih atLeft rest atRight

theorem FetchedTrace.firstReturn_trace_unique {base link : BitVec 64} {layout : LinkLayout}
    {s t u : State} {a b : List InstructionObservation}
    (left : FetchedTrace (program base layout) s a t) (atLeft : t.pc = link)
    (leftFirst : ∀ event ∈ a, event.pc ≠ link)
    (right : FetchedTrace (program base layout) s b u) (atRight : u.pc = link)
    (rightFirst : ∀ event ∈ b, event.pc ≠ link) : a = b ∧ t = u := by
  induction left generalizing b u with
  | nil =>
    cases right with
    | nil => exact ⟨rfl, rfl⟩
    | cons =>
      exact (rightFirst _ List.mem_cons_self atLeft).elim
  | @cons first last ins tail _ live code rest ih =>
    cases right with
    | nil =>
      exact (leftFirst _ List.mem_cons_self atRight).elim
    | @cons _ _ other tail' _ _ code' rest' =>
      cases Option.some.inj (code.symm.trans code')
      obtain ⟨trace, out⟩ := ih atLeft (fun event present => leftFirst event (List.mem_cons_of_mem _ present))
        rest' atRight (fun event present => rightFirst event (List.mem_cons_of_mem _ present))
      exact ⟨congrArg (List.cons _) trace, out⟩

/-- The first return trace is the prefix of any physical execution ending at the same continuation. -/
theorem FetchedTrace.first_prefix {base link : BitVec 64} {layout : LinkLayout}
    {s t u : State} {a b : List InstructionObservation}
    (left : FetchedTrace (program base layout) s a t) (atLeft : t.pc = link)
    (first : ∀ event ∈ a, event.pc ≠ link)
    (right : FetchedTrace (program base layout) s b u) (atRight : u.pc = link) :
    a = b.takeWhile (fun event => event.pc != link) := by
  induction left generalizing u b with
  | nil =>
    cases right with
    | nil => rfl
    | cons =>
      simp [List.takeWhile, instructionObservation, atLeft]
  | @cons start finish op rest allowed live code tail ih =>
    have away : start.pc ≠ link := first _ List.mem_cons_self
    cases right with
    | nil => exact (away atRight).elim
    | @cons _ _ other trace' _ _ code' tail' =>
      cases Option.some.inj (code.symm.trans code')
      have same := ih atLeft (fun e h => first e (List.mem_cons_of_mem _ h)) tail' atRight
      simp only [List.takeWhile, show ((instructionObservation op start).pc != link) = true from
        bne_iff_ne.mpr away]
      exact congrArg (List.cons _) same

variable {s t u : State} {layout : LinkLayout} {h : Resources layout s}

theorem Sequence.first (m : Sequence h t) (w : Wrapper layout s) :
    StepsUntil (program s.pc layout) (fun q => q.pc = s.readReg64 .lr) s t :=
  (m.native w).beforeReturn _ ((m.native w).before w.external)

theorem Sequence.unique (m : Sequence h t) (w : Wrapper layout s)
    (run : StepsUntil (program s.pc layout) (fun q => q.pc = s.readReg64 .lr) s u)
    (link : u.pc = s.readReg64 .lr) : u = t :=
  firstReturn_unique run link (m.first w) m.completed.pc

end Discv5.DeriveKeys.ARM64
