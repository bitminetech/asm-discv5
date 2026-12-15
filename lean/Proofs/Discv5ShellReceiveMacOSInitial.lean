import Proofs.Discv5ShellReceiveMacOSSeries

namespace Discv5.ShellReceive.MacOS

/-- A trace can end in local code, in a child before it returns, or
after a completed native or child operation. -/
inductive Initial {S O A : Type} (step : S → O → S → Prop)
    (act : S → A → List O → S → Prop) (child : S → List O → S → Prop) :
    S → List O → S → Prop where
  | localRun {s t xs} (path : Retired step s xs t) : Initial step act child s xs t
  | inside {s u t xs ys} (front : Retired step s xs u) (part : child u ys t) :
      Initial step act child s (xs ++ ys) t
  | later {s u v t xs ys zs a} (front : Retired step s xs u)
      (reply : act u a ys v) (part : Initial step act child v zs t) :
      Initial step act child s (xs ++ ys ++ zs) t

namespace Series

variable {S O A : Type} {step : S → O → S → Prop} {act : S → A → List O → S → Prop}
    {child : S → List O → S → Prop} {s t : S} {xs : List O} {actions : List A}

structure Transfer (step : S → O → S → Prop) (act : S → A → List O → S → Prop)
    (child : S → List O → S → Prop) (change : S → S) (reply : A → A)
    (safe : O → Prop) (allowed : A → Prop) : Prop where
  body : ∀ {s xs t}, Retired step s xs t → (∀ o ∈ xs, safe o) →
    Retired step (change s) xs (change t)
  full : ∀ {s e xs t}, act s e xs t → allowed e → act (change s) (reply e) xs (change t)
  partialChild : ∀ {s e xs t}, act s e xs t → allowed e → ∀ n < xs.length,
    ∃ mid, child s (xs.take n) mid ∧ child (change s) (xs.take n) (change mid)

theorem take_commutes {change : S → S} {reply : A → A} {safe : O → Prop} {allowed : A → Prop}
    (rule : Transfer step act child change reply safe allowed)
    (run : Series step act s xs actions t) (clear : ∀ o ∈ xs, safe o)
    (outside : ∀ e ∈ actions, allowed e) (n : Nat) :
    ∃ mid, Initial step act child s (xs.take n) mid ∧
      Initial step act child (change s) (xs.take n) (change mid) := by
  induction run generalizing n with
  | finish path =>
    obtain ⟨v,part,_⟩ := path.cut n
    exact ⟨v,.localRun part,.localRun (rule.body part (fun _ h => clear _ (List.mem_of_mem_take h)))⟩
  | @boundary s u v t xs ys zs e rest front effect _ ih =>
    have here : ∀ o ∈ xs, safe o :=
      fun _ h => clear _ (List.mem_append_left _ (List.mem_append_left _ h))
    have changed := rule.body front here
    have grant := outside e (List.mem_cons_self ..)
    by_cases start : n ≤ xs.length
    · rw [List.append_assoc,List.take_append_of_le_length start]
      obtain ⟨w,part,_⟩ := front.cut n
      exact ⟨w,.localRun part,.localRun (rule.body part (fun _ h => here _ (List.mem_of_mem_take h)))⟩
    by_cases middle : n < xs.length + ys.length
    · rw [List.take_append_of_le_length (by rw [List.length_append]; omega),
        List.take_append,List.take_of_length_le (by omega : xs.length ≤ n)]
      obtain ⟨w,part,other⟩ := rule.partialChild effect grant (n-xs.length) (by omega)
      exact ⟨w,.inside front part,.inside changed other⟩
    · rw [List.take_append,List.take_of_length_le (by rw [List.length_append]; omega : (xs ++ ys).length ≤ n)]
      obtain ⟨w,part,other⟩ := ih (fun _ h => clear _ (List.mem_append_right _ h))
        (fun _ h => outside _ (List.mem_cons_of_mem _ h)) (n-(xs++ys).length)
      exact ⟨w,.later front effect part,.later changed (rule.full effect grant) other⟩

end Series

end Discv5.ShellReceive.MacOS
