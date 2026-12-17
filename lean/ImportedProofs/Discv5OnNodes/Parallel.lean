import ImportedProofs.Discv5OnNodes.PublicRoute

namespace Discv5.LookupAdvance
open RequestDispatch

variable {S E : Type} {x y : Op → S → E → S → Prop}
  {xs ys : List Op} {s t u v : S} {es fs : List E}

theorem agree_choice (left : Chain x xs s es t) (right : Chain y ys u fs v)
    (order : xs.map Op.choice = ys.map Op.choice)
    (one : ∀ a ∈ xs, ∀ b ∈ ys, a.choice = b.choice →
      ∀ s e t u f v, x a s e t → y b u f v → e = f) : es = fs := by
  induction left generalizing ys u fs v with
  | nil =>
    cases right with
    | nil => rfl
    | cons => contradiction
  | cons first _ ih =>
    cases right with
    | nil => contradiction
    | cons second rest =>
      simp only [List.map_cons,List.cons.injEq] at order
      rw [one _ List.mem_cons_self _ List.mem_cons_self order.1 _ _ _ _ _ _ first second]
      exact congrArg _ (ih rest order.2 fun a ha b hb =>
        one a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))

end Discv5.LookupAdvance
