import Proofs.Discv5ShellReceiveMacOSCertified

namespace Discv5.ShellReceive.MacOS

namespace Series

variable {S O A : Type} {step : S → O → S → Prop}
    {act : S → A → List O → S → Prop} {s t u : S} {xs ys : List O} {pre : List A} {a : A}

/-- Extending the schedule by one action without adding any retired
instructions places the action exactly at the end of the first execution. -/
theorem last_action (rules : Rules step act) (front : Series step act s xs pre u)
    (full : Series step act s ys (pre ++ [a]) t) (size : xs.length = ys.length) :
    act u a [] t := by
  induction front generalizing ys with
  | finish run =>
    cases full with
    | @boundary _ _ _ _ before during after _ _ path effect tail =>
      obtain ⟨bound,_⟩ := Retired.bounded (step := step) rules.single run path (rules.separate effect)
      simp only [List.length_append] at size
      obtain ⟨_,rfl⟩ := Retired.same_length (step := step) rules.single run path (by omega)
      have short : during = [] := List.eq_nil_of_length_eq_zero (by omega)
      have done : after = [] := List.eq_nil_of_length_eq_zero (by omega)
      cases tail with
      | finish trail =>
        subst during after
        cases trail
        exact effect
  | boundary lead effect _ ih =>
    cases full with
    | boundary path action tail =>
      obtain ⟨rfl,rfl⟩ := Retired.unique (step := step) rules.single lead path
        (rules.separate effect) (rules.separate action)
      obtain ⟨rfl,rfl⟩ := rules.unique effect action
      exact ih tail (by simpa only [List.length_append,Nat.add_left_cancel_iff] using size)

end Series

end Discv5.ShellReceive.MacOS
