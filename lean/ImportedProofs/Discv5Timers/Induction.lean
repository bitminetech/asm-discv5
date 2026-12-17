import ImportedProofs.Discv5Timers.History

namespace Discv5.Timers
open RequestDispatch
open SendMessage (Layout)
open Arm64 (Memory)
open LookupAdvance (Unchanged)

variable {S E : Type} {l : Layout} {code : Word → Prop} {b : Calls} {i : Input}
  {a : Bool} {initial s t : S} {op : Op} {e : E} {xs ys : List Op} {es : List E}
  {read : S → Memory} {step audit : Op → S → E → S → Prop} {inv : Option Op → S → Prop}

/-- At a call the arguments may be installed after a stack-only
    transition. Data grants and the decoded input are valid there too. -/
def Available (l : Layout) (code : Word → Prop) (b : Calls) (i : Input) (a : Bool)
    (op : Op) (m : Memory) :=
  ∀ n, Unchanged l m n → Readable l code b i a n op

theorem Available.here {m} (h : Available l code b i a op m) : Readable l code b i a m op :=
  h m (fun _ _ => rfl)

def Checked (l : Layout) (code : Word → Prop) (b : Calls) (i : Input) (read : S → Memory)
    (audit : Op → S → E → S → Prop) (op : Op) (s : S) (e : E) (t : S) :=
  audit op s e t ∧ Effect l code b i op (read s) (read t)

def Rules (l : Layout) (code : Word → Prop) (b : Calls) (i : Input) (a : Bool)
    (read : S → Memory) (step audit : Op → S → E → S → Prop)
    (initial : S) (inv : Option Op → S → Prop) :=
  ∀ x op y, Edge i a x op y → ∀ s, Prefix step (route i a) initial op s →
    inv x s → Available l code b i a op (read s) →
      Total step (Checked l code b i read audit) op s (inv y)

theorem Rules.follow (rules : Rules l code b i a read step audit initial inv)
    (description : Describes l code b i a (read initial)) {x last : Option Op}
    (path : Path (Edge i a) x xs last) (start : inv x s)
    (split : route i a = ys ++ xs) (run : Chain step ys initial es s)
    (past : History l code b (read initial) (ys.filterMap (Op.action i)) (read s)) :
    (∃ fs u, Chain step xs s fs u) ∧
    ∀ fs u, Chain step xs s fs u →
      Chain audit xs s fs u ∧ inv last u ∧ Result l code b i a (read initial) (read u) := by
  induction path generalizing s ys es with
  | nil =>
    rw [List.append_nil] at split
    rw [← split] at past
    refine ⟨⟨[],_,.nil _⟩,?_⟩
    intro fs u tail
    cases tail
    exact ⟨.nil _,start,history_result past⟩
  | @cons x y z op ops edge tail ih =>
    have ready : Available l code b i a op (read s) :=
      fun _ stable => description.at_call split past stable
    obtain ⟨⟨e,t,first⟩,all⟩ := rules _ _ _ edge _ ⟨_,_,_,split,run⟩ start ready
    have more : route i a = (ys ++ [op]) ++ ops := by simp [split]
    constructor
    · obtain ⟨⟨_,effect⟩,next⟩ := all _ _ first
      obtain ⟨fs,u,endRun⟩ := (ih next more (run.append (.single first)) (past.extend effect)).1
      exact ⟨_,_,.cons first endRun⟩
    · intro fs u rest
      cases rest with
      | cons head after =>
        obtain ⟨⟨checked,effect⟩,next⟩ := all _ _ head
        obtain ⟨safe,post⟩ :=
          (ih next more (run.append (.single head)) (past.extend effect)).2 _ _ after
        exact ⟨.cons checked safe,post⟩

theorem Rules.complete (rules : Rules l code b i a read step audit initial inv)
    (description : Describes l code b i a (read initial))
    (start : inv (some .enter) initial) :
    (∃ es v, Chain step (route i a) initial es v) ∧
    ∀ es v, Chain step (route i a) initial es v →
      Chain audit (route i a) initial es v ∧ inv none v ∧
      Result l code b i a (read initial) (read v) :=
  rules.follow description (route_path i a) start (ys := []) rfl (.nil _) .start

end Discv5.Timers
