import Proofs.Discv5ShellReceiveMacOSSeriesCut

namespace Discv5.ShellReceive.MacOS

namespace Series

variable {S O A : Type} {step : S → O → S → Prop} {act : S → A → List O → S → Prop}
    {s t : S} {xs : List O} {actions : List A}

/-- At an external PC there is no further local instruction. A suspended
run ends here and a continuation consumes the first boundary action. -/
theorem external (run : Series step act s xs actions t) (outside : Retired.Outside step s) :
    (actions = [] ∧ xs = [] ∧ t = s) ∨
    ∃ a rest ys zs u, actions = a :: rest ∧ xs = ys ++ zs ∧
      act s a ys u ∧ Series step act u zs rest t := by
  cases run with
  | finish front =>
    cases front with
    | done => exact .inl ⟨rfl,rfl,rfl⟩
    | next head => exact (outside head).elim
  | boundary front response tail =>
    cases front with
    | done => exact .inr ⟨_,_,_,_,_,rfl,rfl,response,tail⟩
    | next head => exact (outside head).elim

end Series

end Discv5.ShellReceive.MacOS
