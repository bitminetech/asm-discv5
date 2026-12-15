import Proofs.Discv5ShellReceiveMacOSLastAction

namespace Discv5.ShellReceive.MacOS

namespace Certified

variable {S O A B : Type} {step : S → O → S → Prop}
    {act : S → A → List O → S → Prop} {bind : S → B → List O → S → Prop}
    {s t u : S} {xs ys : List O} {es fs : List (A ⊕ B)} {cs ds pre post : List (S → A → Prop)}
    {check : S → A → Prop}

/-- The prefix retains the checks for earlier actions and any resolution
needed to reach the chosen callee. Its reply is confined to the suffix. -/
def Cut (step : S → O → S → Prop) (act : S → A → List O → S → Prop)
    (bind : S → B → List O → S → Prop) (s : S) (xs : List O) (es : List (A ⊕ B))
    (t : S) (pre : List (S → A → Prop)) (check : S → A → Prop) (post : List (S → A → Prop)) :=
  ∃ lead first w stub resolve v a body z tail rest,
    xs = lead ++ stub ++ body ++ tail ∧ es = first ++ resolve ++ [.inl a] ++ rest ∧
    Certified step act bind s lead first w pre ∧
    (resolve = [] ∨ ∃ b, resolve = [.inr b]) ∧
    Series step (Series.combine act bind) w stub resolve v ∧ check v a ∧ act v a body z ∧
    Certified step act bind z tail rest t post

theorem Cut.prepend (h : Certified step act bind s xs es t cs)
    (k : Cut step act bind t ys fs u pre check post) :
    Cut step act bind s (xs ++ ys) (es ++ fs) u (cs ++ pre) check post := by
  obtain ⟨lead,first,w,stub,resolve,v,a,body,z,tail,rest,rfl,rfl,start,binder,entry,ok,call,last⟩ := k
  exact ⟨_,_,w,stub,resolve,v,a,body,z,tail,rest,by simp only [List.append_assoc],
    by simp only [List.append_assoc],h.join start,binder,entry,ok,call,last⟩

theorem Cut.append (h : Cut step act bind s xs es t pre check post)
    (k : Certified step act bind t ys fs u ds) :
    Cut step act bind s (xs ++ ys) (es ++ fs) u pre check (post ++ ds) := by
  obtain ⟨lead,first,w,stub,resolve,v,a,body,z,tail,rest,rfl,rfl,start,binder,entry,ok,call,last⟩ := h
  exact ⟨lead,first,w,stub,resolve,v,a,body,z,_,_,by simp only [List.append_assoc],
    by simp only [List.append_assoc],start,binder,entry,ok,call,last.join k⟩

theorem split_checks {α : Type} {xs ys left right : List α} {x : α}
    (h : xs ++ ys = left ++ x :: right) :
    (∃ more, left = xs ++ more ∧ ys = more ++ x :: right) ∨
    (∃ more, xs = left ++ x :: more ∧ right = more ++ ys) := by
  rcases List.append_eq_append_iff.mp h with done | ⟨_|⟨a,as⟩,hx,hy⟩
  · exact .inl done
  · exact .inl ⟨[],by simpa using hx.symm,by simpa using hy.symm⟩
  simp only [List.cons_append,List.cons.injEq] at hy
  exact .inr ⟨as,by rw [hy.1];exact hx,hy.2⟩

theorem cut (rules : Series.Rules step (Series.combine act bind))
    (h : Certified step act bind s xs es t cs) (eq : cs = pre ++ check :: post) :
    Cut step act bind s xs es t pre check post := by
  induction h generalizing pre post with
  | block =>
    cases pre <;> simp at eq
  | @call s xs events w a t test binder entry ok run =>
    cases pre with
    | cons _ pre => simp at eq
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      have real := Series.last_action rules entry run rfl
      exact ⟨[],[],s,xs,events,w,a,[],t,[],[],by simp,by simp,.block (.done _),binder,
        entry,ok,real,.block (.done _)⟩
  | @child s a xs t test ok run =>
    cases pre with
    | cons _ pre => simp at eq
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact ⟨[],[],s,[],[],s,a,xs,t,[],[],by simp,rfl,.block (.done _),.inl rfl,
        .finish (.done _),ok,run,.block (.done _)⟩
  | join first second left right =>
    rcases split_checks eq with ⟨more,rfl,b⟩ | ⟨more,a,rfl⟩
    · exact Cut.prepend first (right b)
    exact Cut.append (left a) second

end Certified

end Discv5.ShellReceive.MacOS
