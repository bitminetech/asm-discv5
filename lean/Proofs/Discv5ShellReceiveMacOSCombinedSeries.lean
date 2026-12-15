import Proofs.Discv5ShellReceiveMacOSExternalSeries

namespace Discv5.ShellReceive.MacOS

namespace Series

variable {S O A B : Type} {step : S → O → S → Prop}
    {act : S → A → List O → S → Prop} {extra : S → B → List O → S → Prop}
    {s t u : S} {xs ys : List O} {actions : List A}

def combine (act : S → A → List O → S → Prop) (extra : S → B → List O → S → Prop)
    (s : S) : A ⊕ B → List O → S → Prop
  | .inl a => act s a
  | .inr b => extra s b

theorem Rules.combine (left : Rules step act) (right : Rules step extra) :
    Rules step (Series.combine act extra) := by
  refine ⟨left.single,?_,?_⟩
  · intro v e path w h
    cases e with
    | inl a => exact left.separate (e := a) h
    | inr b => exact right.separate (e := b) h
  · intro v e first second w z h k
    cases e with
    | inl a => exact left.unique (e := a) h k
    | inr b => exact right.unique (e := b) h k

theorem includeLeft (h : Series step act s xs actions t) (extra : S → B → List O → S → Prop) :
    Series step (combine act extra) s xs (actions.map Sum.inl) t := by
  induction h with
  | finish path => exact .finish path
  | boundary front response tail ih => exact .boundary front response ih

theorem rightEvent {e : B} (h : extra t e [] u) (lead : Retired step s xs t) :
    Series step (combine act extra) s xs [.inr e] u := by
  simpa only [List.append_nil] using
    (Series.boundary (act := combine act extra) (a := .inr e) lead h (.finish (.done u)))

theorem leftEvent {e : A} {schedule : List (A ⊕ B)}
    (h : Series step (combine act extra) s xs schedule t) (a : act t e ys u) :
    Series step (combine act extra) s (xs ++ ys) (schedule ++ [.inl e]) u :=
  h.append (Series.one (act := combine act extra) (e := .inl e) a)

end Series

end Discv5.ShellReceive.MacOS
