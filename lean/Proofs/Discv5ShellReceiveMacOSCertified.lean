import Proofs.Discv5ShellReceiveMacOSCombinedSeries

namespace Discv5.ShellReceive.MacOS

/-- Each contract is checked at the export reached along the same instruction
trace as the completed call. The only preceding boundary allowed within a
call is its optional loader action. An internal child instead retires its
own instructions under the checked callee relation. -/
inductive Certified {S O A B : Type} (step : S → O → S → Prop)
    (act : S → A → List O → S → Prop) (bind : S → B → List O → S → Prop) :
    S → List O → List (A ⊕ B) → S → List (S → A → Prop) → Prop where
  | block {s xs t} (run : Retired step s xs t) : Certified step act bind s xs [] t []
  | call {s xs pre u a t check} (binder : pre = [] ∨ ∃ b, pre = [.inr b])
      (entry : Series step (Series.combine act bind) s xs pre u)
      (effect : check u a)
      (run : Series step (Series.combine act bind) s xs (pre ++ [.inl a]) t) :
      Certified step act bind s xs (pre ++ [.inl a]) t [check]
  | child {s a xs t check} (effect : check s a) (run : act s a xs t) :
      Certified step act bind s xs [.inl a] t [check]
  | join {s xs es u cs ys fs t ds} (first : Certified step act bind s xs es u cs)
      (second : Certified step act bind u ys fs t ds) :
      Certified step act bind s (xs ++ ys) (es ++ fs) t (cs ++ ds)

theorem Certified.run {S O A B : Type} {step : S → O → S → Prop}
    {act : S → A → List O → S → Prop} {bind : S → B → List O → S → Prop}
    {s xs es t checks} (h : Certified step act bind s xs es t checks) :
    Series step (Series.combine act bind) s xs es t := by
  induction h with
  | block path => exact .finish path
  | call _ _ _ path => exact path
  | @child _ a _ _ _ _ path => exact Series.one (act := Series.combine act bind) (e := .inl a) path
  | join _ _ l r => exact l.append r

end Discv5.ShellReceive.MacOS
