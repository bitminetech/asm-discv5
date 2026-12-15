import Proofs.Discv5ShellReceiveMacOSSeries

namespace Discv5.ShellReceive.MacOS

namespace Series

variable {S O A : Type} {step : S → O → S → Prop} {act : S → A → List O → S → Prop}
    {s t u : S} {xs ys : List O} {actions : List A}

theorem localPrefix (rules : Rules step act) (run : Series step act s xs actions t)
    (last : Retired.Outside step t) (part : Retired step s ys u) :
    ∃ rest, xs = ys ++ rest ∧ Series step act u rest actions t := by
  obtain ⟨rest,pending,eq,remaining,tail⟩ :=
    bounded rules (.finish part) run last ⟨actions,rfl⟩
  exact ⟨rest,eq,by rw [remaining]; exact tail⟩

end Series

end Discv5.ShellReceive.MacOS
