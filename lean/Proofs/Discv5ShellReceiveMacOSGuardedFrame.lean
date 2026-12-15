import Proofs.Discv5ShellReceiveMacOSGuarded

namespace Discv5.ShellReceive.MacOS

variable {S O A B V : Type} {step : S → O → S → Prop}
    {act : S → A → List O → S → Prop} {bind : S → B → List O → S → Prop}
    {s t : S} {xs : List O} {es : List (A ⊕ B)} {cs : List (S → A → Prop)}
    {p : O → Prop} {q : A ⊕ B → Prop} {read : S → V}

def FrameCheck (read : S → V) (act : S → A → List O → S → Prop) (check : S → A → Prop) :=
  ∀ {u a ys v}, check u a → act u a ys v → read v = read u

def FrameList (read : S → V) (act : S → A → List O → S → Prop) (checks : List (S → A → Prop)) :=
  ∀ check ∈ checks, FrameCheck read act check

theorem FrameList.append {ds : List (S → A → Prop)}
    (left : FrameList read act cs) (right : FrameList read act ds) :
    FrameList read act (cs ++ ds) :=
  by
    intro c m
    rcases List.mem_append.mp m with h | h
    · exact left c h
    exact right c h

theorem FrameList.cons {c : S → A → Prop} (first : FrameCheck read act c)
    (rest : FrameList read act cs) : FrameList read act (c :: cs) := by
  intro check m
  rcases List.mem_cons.mp m with rfl | h
  · exact first
  exact rest _ h

theorem FrameList.nil : FrameList read act [] := fun _ m => nomatch m

structure FrameRules (read : S → V) (p : O → Prop) (q : A ⊕ B → Prop)
    (step : S → O → S → Prop) (act : S → A → List O → S → Prop)
    (bind : S → B → List O → S → Prop) : Prop where
  rules : Series.Rules step (Series.combine act bind)
  code : ∀ {s o t}, step s o t → p o → read t = read s
  loader : ∀ {s b xs t}, bind s b xs t → q (.inr b) → read t = read s

namespace FrameRules

variable (f : FrameRules read p q step act bind)

include f in
theorem retired (run : Retired step s xs t) (safe : ∀ o ∈ xs, p o) : read t = read s := by
  induction run with
  | done => rfl
  | next first _ ih =>
    exact (ih fun _ m => safe _ (.tail _ m)).trans (f.code first (safe _ (.head _)))

include f in
theorem route (run : Series step (Series.combine act bind) s xs es t)
    (onlyBinder : ∀ e ∈ es, ∃ b, e = .inr b)
    (safe : ∀ o ∈ xs, p o) (bound : ∀ e ∈ es, q e) : read t = read s := by
  induction run with
  | finish run => exact f.retired run safe
  | boundary front action _ ih =>
    obtain ⟨b,rfl⟩ := onlyBinder _ (.head _)
    simp only [List.mem_append, List.mem_cons] at safe bound
    exact (ih (fun _ m => onlyBinder _ (.tail _ m)) (fun _ m => safe _ (.inr m))
      (fun _ m => bound _ (.inr m))).trans ((f.loader (b := b) action (bound _ (.inl rfl))).trans
        (f.retired front fun _ m => safe _ (.inl (.inl m))))

include f in
theorem guarded (h : Guarded p q step act bind s xs es t cs)
    (allowed : FrameList read act cs) : read t = read s := by
  obtain ⟨cert,safe,bound⟩ := h
  induction cert with
  | block run => exact f.retired run safe
  | @call _ _ pre _ a _ check shape entry effect path =>
    have one : ∀ e ∈ pre, ∃ b, e = Sum.inr b := by
      rcases shape with rfl | ⟨b,rfl⟩
      · simp
      simp
    have before := f.route entry one safe (fun e m => bound _ (List.mem_append_left _ m))
    have call := Series.last_action f.rules entry path rfl
    exact (allowed check (.head _) effect call).trans before
  | child effect path => exact allowed _ (.head _) effect path
  | join _ _ left right =>
    simp only [List.mem_append] at safe bound
    exact (right (fun _ m => allowed _ (List.mem_append_right _ m))
      (fun _ m => safe _ (.inr m)) (fun _ m => bound _ (.inr m))).trans
        (left (fun _ m => allowed _ (List.mem_append_left _ m))
          (fun _ m => safe _ (.inl m)) (fun _ m => bound _ (.inl m)))

end FrameRules

end Discv5.ShellReceive.MacOS
