import ImportedProofs.Discv5OnMessagePacket.Plan

namespace Discv5.OnMessagePacket
open RequestDispatch (Chain)

variable {A S E : Type} {step audit : Part A → S → E → S → Prop}
  {s t u : S} {es : List E} {op : Part A} {ops more : List (Part A)} {e : E}
  {post : S → Prop}

theorem split_chain (path : Chain step (ops ++ more) s es u) :
    ∃ t xs ys, Chain step ops s xs t ∧ Chain step more t ys u ∧ es = xs ++ ys := by
  induction ops generalizing s es with
  | nil => exact ⟨s,[],es,.nil _,path,rfl⟩
  | cons op ops ih =>
    cases path with
    | cons first tail =>
      obtain ⟨t,xs,ys,left,right,rfl⟩ := ih tail
      exact ⟨t,_,ys,.cons first left,right,rfl⟩

/-- Existence and coverage of every execution are separate obligations.
    The audited relation may strengthen the machine step only after the
    caller has established the relevant entry conditions. -/
def Complete (step audit : Part A → S → E → S → Prop) (ops : List (Part A))
    (s : S) (post : S → Prop) : Prop :=
  (∃ es t, Chain step ops s es t) ∧
  ∀ es t, Chain step ops s es t → Chain audit ops s es t ∧ post t

def Block (step audit : Part A → S → E → S → Prop) (ops : List (Part A)) (s t : S) :=
  Complete step audit ops s (fun v => v = t)

theorem Block.single (run : step op s e t) (safe : audit op s e t)
    (unique : ∀ f v, step op s f v → v = t ∧ f = e) : Block step audit [op] s t := by
  refine ⟨⟨_,_,.single run⟩,?_⟩
  intro trace v path
  cases path with
  | cons first tail =>
    cases tail
    obtain ⟨rfl,rfl⟩ := unique _ _ first
    exact ⟨.single safe,rfl⟩

theorem Block.prepend (left : Block step audit ops s t)
    (right : Complete step audit more t post) : Complete step audit (ops ++ more) s post := by
  obtain ⟨⟨xs,v,path⟩,checked⟩ := left
  obtain ⟨_,rfl⟩ := checked _ _ path
  obtain ⟨⟨ys,u,rest⟩,finish⟩ := right
  refine ⟨⟨_,_,path.append rest⟩,?_⟩
  intro trace w execution
  obtain ⟨mid,_,_,first,second,rfl⟩ := split_chain execution
  obtain ⟨a,eq⟩ := checked _ _ first
  subst mid
  obtain ⟨b,h⟩ := finish _ _ second
  exact ⟨a.append b,h⟩

theorem Block.append (left : Block step audit ops s t) (right : Block step audit more t u) :
    Block step audit (ops ++ more) s u := left.prepend right

theorem Block.complete (path : Block step audit ops s t) (result : post t) :
    Complete step audit ops s post := by
  refine ⟨path.1,?_⟩
  intro es v run
  obtain ⟨check,rfl⟩ := path.2 _ _ run
  exact ⟨check,result⟩

theorem Complete.cons (existsStep : ∃ e t, step op s e t)
    (all : ∀ e t, step op s e t → audit op s e t ∧ Complete step audit ops t post) :
    Complete step audit (op :: ops) s post := by
  obtain ⟨e,t,first⟩ := existsStep
  obtain ⟨_,_,tail⟩ := (all _ _ first).2.1
  refine ⟨⟨_,_,.cons first tail⟩,?_⟩
  intro es v run
  cases run with
  | cons start rest =>
    obtain ⟨a,remaining⟩ := all _ _ start
    obtain ⟨b,h⟩ := remaining.2 _ _ rest
    exact ⟨.cons a b,h⟩

end Discv5.OnMessagePacket
