import Proofs.Discv5ShellReceiveMacOSCertified

namespace Discv5.ShellReceive.MacOS

theorem Certified.empty {S O A B : Type} {step : S → O → S → Prop}
    {act : S → A → List O → S → Prop} {bind : S → B → List O → S → Prop}
    {s xs es t checks} (h : Certified step act bind s xs es t checks)
    (zero : checks = []) : es = [] := by
  induction h with
  | block => rfl
  | call | child => contradiction
  | join _ _ left right =>
    obtain ⟨x,y⟩ := List.append_eq_nil_iff.mp zero
    rw [left x,right y];rfl

end Discv5.ShellReceive.MacOS
