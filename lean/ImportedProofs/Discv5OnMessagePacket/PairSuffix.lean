import ImportedProofs.Discv5OnMessagePacket.Plan

namespace Discv5.OnMessagePacket
open RequestDispatch (Chain Prefix)

variable {A S E : Type} {raw raw' left right : Part A → S → E → S → Prop}
    {paired : Part A → S × S → E × E → S × S → Prop}
    {initial other s s' t t' : S} {plan before ops : List (Part A)}
    {es fs prior prior' : List E}

/-- Align the states reached at each cut point using the two actual
    execution prefixes. Neither side assumes the other's path exists. -/
theorem pair_suffix
    (first : ∀ op u e v, left op u e v → raw op u e v)
    (second : ∀ op u e v, right op u e v → raw' op u e v)
    (one : ∀ op u u' e f v v', Prefix raw plan initial op u → Prefix raw' plan other op u' →
      left op u e v → right op u' f v' → paired op (u,u') (e,f) (v,v'))
    (decomp : plan = before ++ ops)
    (a : Chain raw before initial prior s) (b : Chain raw' before other prior' s')
    (xs : Chain left ops s es t) (ys : Chain right ops s' fs t') :
    Chain paired ops (s,s') (es.zip fs) (t,t') := by
  induction xs generalizing before prior prior' s' fs with
  | nil => cases ys; exact .nil _
  | @cons op rest u v w e trace x _ ih =>
    cases ys with
    | cons y tail =>
      refine .cons (one _ _ _ _ _ _ _ ⟨_,_,_,decomp,a⟩ ⟨_,_,_,decomp,b⟩ x y) ?_
      have next : plan = (before ++ [op]) ++ rest := by simp [decomp]
      exact ih next (a.append (.single (first _ _ _ _ x)))
        (b.append (.single (second _ _ _ _ y))) tail

end Discv5.OnMessagePacket
