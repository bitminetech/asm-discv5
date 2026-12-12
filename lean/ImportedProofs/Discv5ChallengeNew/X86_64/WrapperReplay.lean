import ImportedProofs.Discv5ChallengeNew.X86_64.Calls
import ImportedProofs.Discv5RandomX86_64.Path

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (DataAccess)

theorem fetch_peer {base : Val} {s : Cpu} {i : Instr}
    (fetched : fetch base s = some i) (m : Mem)
    (same : ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → m.read p = s.mem.read p) :
    fetch base {s with mem := m} = some i := by
  unfold fetch at fetched ⊢
  dsimp only
  by_cases site : (s.rip - base).toNat ∈ offsets
  · simp only [site, if_true] at fetched ⊢
    obtain ⟨decoded, checked⟩ := Option.filter_eq_some_iff.mp fetched
    apply Option.filter_eq_some_iff.mpr
    refine ⟨decoded, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at checked ⊢
    refine ⟨checked.1, ?_⟩
    intro j within
    rw [same _ ⟨j, within, rfl⟩]
    exact checked.2 j within
  · rw [if_neg site] at fetched
    cases fetched

/-- A native wrapper prefix stops immediately when its designated boundary is
reached. Child calls are retired here, then the child paths are composed at
their exact continuations. -/
inductive WrapperReplay (base stop : Val) : Cpu → List Event → Cpu → Prop where
  | nil (s : Cpu) : WrapperReplay base stop s [] s
  | step {s t : Cpu} {i : Instr} {d : List DataAccess} {events : List Event} :
      s.ms = none → s.flags.df = false → s.rip ≠ stop →
      Random.X86_64.Supported i → fetch base s = some i →
      Random.X86_64.accesses i s = some d →
      WrapperReplay base stop (X86.step i s) events t →
      WrapperReplay base stop s ((s.rip, i, d) :: events) t

theorem WrapperReplay.splitAt {base stop : Val} {s t : Cpu} {events : List Event}
    (path : WrapperReplay base stop s events t) (cut : Nat) :
    ∃ u, WrapperReplay base stop s (events.take cut) u ∧
      WrapperReplay base stop u (events.drop cut) t := by
  induction path generalizing cut with
  | nil s => simpa only [List.take_nil, List.drop_nil] using
      (show ∃ u, WrapperReplay base stop s [] u ∧ WrapperReplay base stop u [] s from
        ⟨s, .nil _, .nil _⟩)
  | step live forward inside supported fetched seen rest ih =>
    cases cut with
    | zero => exact ⟨_, .nil _, .step live forward inside supported fetched seen rest⟩
    | succ n =>
      obtain ⟨u, head, tail⟩ := ih n
      exact ⟨u, .step live forward inside supported fetched seen head, tail⟩

theorem WrapperReplay.prefix {base stop : Val} {s t u : Cpu} {whole head : List Event}
    (complete : WrapperReplay base stop s whole t) (returned : t.rip = stop)
    (part : WrapperReplay base stop s head u) :
    ∃ tail, whole = head ++ tail ∧ WrapperReplay base stop u tail t := by
  induction complete generalizing u head with
  | nil s =>
    cases part with
    | nil => exact ⟨[], rfl, .nil _⟩
    | step _ _ before _ _ _ _ => exact (before returned).elim
  | step live forward before supported f seen rest ih =>
    cases part with
    | nil => exact ⟨_, rfl, .step live forward before supported f seen rest⟩
    | step _ _ _ _ f' seen' rest' =>
      cases Option.some.inj (f.symm.trans f')
      cases Option.some.inj (seen.symm.trans seen')
      obtain ⟨tail, trace, replay⟩ := ih returned rest'
      exact ⟨tail, congrArg (List.cons _) trace, replay⟩

inductive WrapperSchedule (base stop : Val) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Event → Cpu → Prop where
  | nil (tick : Nat) (s : Cpu) : WrapperSchedule base stop env tick s [] s
  | step {tick : Nat} {s next out : Cpu} {i : Instr} {data : List DataAccess} {events : List Event} :
      s.ms = none → s.rip ≠ stop →
      fetch base {s with mem := env.memory tick s} = some i →
      X86.step i {s with mem := env.memory tick s} = next →
      Random.X86_64.accesses i {s with mem := env.memory tick s} = some data →
      (∀ p, ¬ObservedByte data true p → next.mem.read p = (env.memory tick s).read p) →
      ¬DataRace (ReportedAccess s.rip i data) (env.event tick s) →
      WrapperSchedule base stop env (tick + 1) next events out →
      WrapperSchedule base stop env tick s ((s.rip, i, data) :: events) out

theorem WrapperReplay.schedule {base stop : Val} {s t : Cpu} {events : List Event}
    (path : WrapperReplay base stop s events t) {scope : BorrowScope} (env : Environment scope)
    (granted : Random.X86_64.Audited scope events) (tick : Nat)
    (memory : Mem) (kept : KeepsBorrowed scope s.mem.read memory.read) :
    ∃ final, WrapperSchedule base stop env tick {s with mem := memory} events {t with mem := final} ∧
      KeepsBorrowed scope t.mem.read final.read := by
  induction path generalizing tick memory with
  | nil => exact ⟨memory, .nil _ _, kept⟩
  | @step s t i data events live forward before allowed fetched seen tail ih =>
    let actual := {s with mem := memory}
    let peer := env.memory tick actual
    have allReads := kept.trans (env.keeps tick actual)
    have grant := granted _ List.mem_cons_self
    have retry := fetch_peer fetched peer (fun p code => allReads _ (grant.1 p (.inl code)))
    obtain ⟨effect, writes, after, run⟩ := Random.X86_64.effect_of i s peer data allowed live forward seen
      (fun p read => allReads _ (grant.1 p (.inr read)))
    have keepAfter : KeepsBorrowed scope (X86.step i s).mem.read (effect.apply peer).read := by
      rw [after]
      exact effect.keeps allReads
    obtain ⟨final, rest, result⟩ := ih
      (fun e mem => granted e (List.mem_cons_of_mem _ mem)) (tick + 1) _ keepAfter
    exact ⟨final, .step live before retry run ((Random.X86_64.access_mem i s peer).trans seen)
      (fun p outside => effect.frame peer p (fun inside => outside (writes p inside)))
      (borrow_accesses_race_free _ _ _ grant (env.permitted tick actual)) rest, result⟩

end Discv5.ChallengeNew.X86_64
