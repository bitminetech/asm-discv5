import Proofs.Discv5ShellReceiveMacOSInitial
import Proofs.Discv5ShellReceiveMacOSCombinedSeries

namespace Discv5.ShellReceive.MacOS

namespace Series

variable {S O A : Type} {step : S → O → S → Prop} {act : S → A → List O → S → Prop}
    {child : S → List O → S → Prop} {s t : S} {xs : List O} {actions : List A}

theorem Transfer.commutes {change : S → S} {reply : A → A} {safe : O → Prop} {allowed : A → Prop}
    (rule : Transfer step act child change reply safe allowed)
    (run : Series step act s xs actions t) (clear : ∀ o ∈ xs, safe o)
    (outside : ∀ e ∈ actions, allowed e) :
    Series step act (change s) xs (actions.map reply) (change t) := by
  induction run with
  | finish path => exact .finish (rule.body path clear)
  | boundary front effect _ ih =>
    refine .boundary (rule.body front ?_) (rule.full effect (outside _ (List.mem_cons_self ..)))
      (ih ?_ ?_)
    · exact fun _ h => clear _ (List.mem_append_left _ (List.mem_append_left _ h))
    · exact fun _ h => clear _ (List.mem_append_right _ h)
    · exact fun _ h => outside _ (List.mem_cons_of_mem _ h)

end Series

end Discv5.ShellReceive.MacOS
