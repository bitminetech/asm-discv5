import ImportedProofs.Discv5Timers.Induction

namespace Discv5.Timers
open RequestDispatch
open SendMessage (Layout)
open Arm64 (Memory)
open LookupAdvance (Unchanged)

variable {S E : Type} {l : Layout} {code : Word → Prop} {b : Calls} {i : Input}
  {a : Bool} {initial s t s' t' : S} {xs : List Op} {es fs : List E}
  {read : S → Memory} {step audit : Op → S → E → S → Prop} {inv : Option Op → S → Prop}

def Observed (l : Layout) (code : Word → Prop) (b : Calls) (i : Input) (a : Bool)
    (read : S → Memory) (step audit : Op → S → E → S → Prop) (initial : S)
    (op : Op) (s : S) (e : E) (t : S) :=
  Prefix step (route i a) initial op s ∧ Checked l code b i read audit op s e t

theorem Rules.observed (rules : Rules l code b i a read step audit initial inv) :
    Rules l code b i a read step (Observed l code b i a read step audit initial) initial inv := by
  intro x op y edge s prior pre data
  obtain ⟨existsRun,all⟩ := rules x op y edge s prior pre data
  refine ⟨existsRun,?_⟩
  intro e t run
  obtain ⟨checked,post⟩ := all e t run
  exact ⟨⟨⟨prior,checked⟩,checked.2⟩,post⟩

theorem pair_chains {left right : Op → S → E → S → Prop}
    {pair : Op → (S × S) → E → (S × S) → Prop}
    (one : ∀ op s s' e f t t', left op s e t → right op s' f t' →
      e = f ∧ pair op (s,s') e (t,t'))
    (first : Chain left xs s es t) (second : Chain right xs s' fs t') :
    es = fs ∧ Chain pair xs (s,s') es (t,t') := by
  induction first generalizing s' fs t' with
  | nil => cases second; exact ⟨rfl,.nil _⟩
  | cons head _ ih =>
    cases second with
    | cons next tail =>
      obtain ⟨rfl,step⟩ := one _ _ _ _ _ _ _ head next
      obtain ⟨rfl,rest⟩ := ih tail
      exact ⟨rfl,.cons step rest⟩

end Discv5.Timers
