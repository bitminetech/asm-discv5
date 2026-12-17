import ImportedProofs.Discv5OnNodes.Aligned

namespace Discv5.OnNodes
open RequestDispatch

variable {S E : Type} {x y : OnNodes.Op → S → E → S → Prop}
  {xs : List OnNodes.Op} {s t u v : S} {es fs : List E} {check : E → E → Prop}
  {allowed : OnNodes.Op → S → S → S → S → Prop}
  {a b : OnNodes.Op → S → E → S → Prop}

/-- The two chains share the same call order. Keep their real
    intermediate states and the corresponding release at every step. -/
def Coupled (a b : OnNodes.Op → S → E → S → Prop)
    (allowed : OnNodes.Op → S → S → S → S → Prop)
    (op : OnNodes.Op) (before : S × S) (events : E × E) (after : S × S) :=
  a op before.1 events.1 after.1 ∧ b op before.2 events.2 after.2 ∧
    allowed op before.1 before.2 after.1 after.2

theorem couple (left : Chain x xs s es t) (right : Chain y xs u fs v)
    (one : ∀ op s e t u f v, x op s e t → y op u f v →
      check e f ∧ a op s e t ∧ b op u f v ∧ allowed op s u t v) :
    Aligned check es fs ∧ Chain (Coupled a b allowed) xs (s,u) (es.zip fs) (t,v) := by
  induction left generalizing u fs v with
  | nil =>
    cases right
    exact ⟨.nil,.nil _⟩
  | cons first _ ih =>
    cases right with
    | cons second rest =>
      obtain ⟨paired,approved⟩ := one _ _ _ _ _ _ _ first second
      obtain ⟨aligned,tail⟩ := ih rest
      refine ⟨.cons paired aligned,.cons ?_ tail⟩
      exact approved

end Discv5.OnNodes
