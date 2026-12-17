import ImportedProofs.Discv5NodesPack.Script

namespace Discv5.NodesPack

/-- A trace concatenates exact replay segments, keeping caller states and
    child executions adjacent. No phase invariant occurs in this relation. -/
inductive Chain {S E : Type} (step : Op → S → E → S → Prop) :
    List Op → S → List E → S → Prop where
  | nil (s) : Chain step [] s [] s
  | cons {a as s t u e es} (one : step a s e t) (all : Chain step as t es u) :
      Chain step (a::as) s (e::es) u

variable {S E : Type} {step check : Op → S → E → S → Prop}
    {xs ys : List Op} {s t u : S} {e : E} {es fs : List E} {op : Op}

theorem Chain.append (a : Chain step xs s es t) (b : Chain step ys t fs u) :
    Chain step (xs++ys) s (es++fs) u := by
  induction a with
  | nil => exact b
  | cons first _ ih => exact .cons first (ih b)

theorem Chain.single (h : step op s e t) : Chain step [op] s [e] t := .cons h (.nil _)

theorem Chain.length (h : Chain step xs s es t) : es.length = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Chain.map (run : Chain step xs s es t)
    (f : ∀ a s e t, step a s e t → check a s e t) : Chain check xs s es t := by
  induction run with
  | nil => exact .nil _
  | cons one _ ih => exact .cons (f _ _ _ _ one) ih

theorem Chain.agree {other : Op → S → E → S → Prop} {s' t' : S}
    (left : Chain step xs s es t) (right : Chain other xs s' fs t')
    (f : ∀ a ∈ xs, ∀ s e t s' e' t', step a s e t → other a s' e' t' → e = e') :
    es = fs := by
  induction left generalizing s' fs t' with
  | nil => cases right; rfl
  | cons one _ ih =>
    cases right with
    | cons first tail =>
      exact congrArg₂ List.cons (f _ (by simp) _ _ _ _ _ _ one first)
        (ih tail (fun a h => f a (List.mem_cons_of_mem _ h)))

theorem Chain.cost (run : Chain step xs s es t) (price : E → Nat) (allowance : Op → Nat)
    (f : ∀ a s e t, step a s e t → price e ≤ allowance a) :
    (es.map price).sum ≤ (xs.map allowance).sum := by
  induction run with
  | nil => exact Nat.le_refl _
  | cons one _ ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact Nat.add_le_add (f _ _ _ _ one) ih

def Prefix (step : Op → S → E → S → Prop) (script : List Op) (initial : S)
    (op : Op) (s : S) : Prop :=
  ∃ before tail es, script = before ++ op :: tail ∧ Chain step before initial es s

def Total (step : Op → S → E → S → Prop) (check : Op → S → E → S → Prop)
    (op : Op) (s : S) (post : S → Prop) : Prop :=
  (∃ e t, step op s e t) ∧ ∀ e t, step op s e t → check op s e t ∧ post t

theorem Total.single {post : S → Prop}
    (run : step op s e t) (unique : ∀ f u, step op s f u → f = e ∧ u = t)
    (safe : check op s e t) (done : post t) : Total step check op s post := by
  refine ⟨⟨e,t,run⟩,?_⟩
  intro f u raw
  obtain ⟨rfl,rfl⟩ := unique _ _ raw
  exact ⟨safe,done⟩

variable {initial : S} {flag : SendMessage.Word} {r : NodesSend.Request} {i : SendMessage.Input}
    {tag last : Phase} {inv : Phase → S → Prop}

def Rules (step check : Op → S → E → S → Prop) (flag : SendMessage.Word)
    (r : NodesSend.Request) (i : SendMessage.Input) (initial : S)
    (inv : Phase → S → Prop) :=
  ∀ x a y, Edge flag r i x a y → ∀ s, Prefix step (script flag r) initial a s →
    inv x s → Total step check a s (inv y)

theorem Rules.all (h : Rules step check flag r i initial inv)
    (route : Path (Edge flag r i) tag xs last) (pre : inv tag s)
    (splitAt : script flag r = ys ++ xs) (prior : Chain step ys initial es s) :
    (∃ fs t, Chain step xs s fs t) ∧
      ∀ fs t, Chain step xs s fs t → Chain check xs s fs t ∧ inv last t := by
  induction route generalizing ys es s with
  | nil =>
    refine ⟨⟨[],_,.nil _⟩,?_⟩
    intro fs t run
    cases run
    exact ⟨.nil _,pre⟩
  | @cons x y z a as edge rest ih =>
    obtain ⟨⟨e,t,one⟩,all⟩ := h _ _ _ edge s ⟨_,_,_,splitAt,prior⟩ pre
    have nextEq : script flag r = (ys ++ [a]) ++ as := by simp [splitAt]
    constructor
    · obtain ⟨fs,v,tail⟩ := (ih (all _ _ one).2 nextEq (prior.append (.single one))).1
      exact ⟨_,_,.cons one tail⟩
    · intro fs v run
      cases run with
      | cons first tail =>
        obtain ⟨safe,atNext⟩ := all _ _ first
        obtain ⟨audit,post⟩ := (ih atNext nextEq (prior.append (.single first))).2 _ _ tail
        exact ⟨.cons safe audit,post⟩

theorem Rules.complete (h : Rules step check flag r i initial inv) (ready : Ready r)
    (start : inv .entry initial) :
    (∃ es t, Chain step (script flag r) initial es t) ∧
      ∀ es t, Chain step (script flag r) initial es t →
        Chain check (script flag r) initial es t ∧ inv (.done (reference r).length) t :=
  h.all (program_path ready i flag) start (ys := []) rfl (.nil initial)

end Discv5.NodesPack
