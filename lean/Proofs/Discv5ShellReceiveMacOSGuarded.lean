import Proofs.Discv5ShellReceiveMacOSCertifiedCut

namespace Discv5.ShellReceive.MacOS

/-- Check each retired access and each native/loader boundary against the
same separation policy. Concatenation preserves the policy on both lists. -/
structure Guarded {S O A B : Type} (access : O → Prop) (boundary : A ⊕ B → Prop)
    (step : S → O → S → Prop) (act : S → A → List O → S → Prop)
    (bind : S → B → List O → S → Prop) (s : S) (xs : List O) (es : List (A ⊕ B))
    (t : S) (cs : List (S → A → Prop)) : Prop where
  certificate : Certified step act bind s xs es t cs
  readsWrites : ∀ o ∈ xs, access o
  effects : ∀ e ∈ es, boundary e

namespace Guarded

variable {S O A B : Type} {step : S → O → S → Prop}
    {act : S → A → List O → S → Prop} {bind : S → B → List O → S → Prop}
    {s t u : S} {xs ys : List O} {es fs : List (A ⊕ B)} {cs ds : List (S → A → Prop)}
    {p : O → Prop} {q : A ⊕ B → Prop}

theorem run (h : Guarded p q step act bind s xs es t cs) :
    Series step (Series.combine act bind) s xs es t := h.certificate.run

theorem block (path : Retired step s xs t) (safe : ∀ o ∈ xs, p o) :
    Guarded p q step act bind s xs [] t [] :=
  ⟨.block path,safe,fun _ m => nomatch m⟩

theorem join (h : Guarded p q step act bind s xs es t cs)
    (k : Guarded p q step act bind t ys fs u ds) :
    Guarded p q step act bind s (xs ++ ys) (es ++ fs) u (cs ++ ds) :=
  ⟨h.certificate.join k.certificate,
    fun o m => (List.mem_append.mp m).elim (h.readsWrites o) (k.readsWrites o),
    fun e m => (List.mem_append.mp m).elim (h.effects e) (k.effects e)⟩

theorem take_visit {pre post : List (S → A → Prop)} {test : S → A → Prop}
    (rules : Series.Rules step (Series.combine act bind))
    (h : Guarded p q step act bind s xs es t cs) (split : cs = pre ++ test :: post) :
    ∃ lead first w stub resolve v a body z tail rest,
      xs = lead ++ stub ++ body ++ tail ∧ es = first ++ resolve ++ [.inl a] ++ rest ∧
      Guarded p q step act bind s lead first w pre ∧
      (resolve = [] ∨ ∃ b, resolve = [.inr b]) ∧
      Series step (Series.combine act bind) w stub resolve v ∧ test v a ∧ act v a body z ∧
      Certified step act bind z tail rest t post ∧
      (∀ o ∈ stub, p o) ∧ (∀ e ∈ resolve, q e) := by
  obtain ⟨lead,first,w,stub,resolve,v,a,body,z,tail,rest,rfl,rfl,front,one,run,ok,call,last⟩ :=
    h.certificate.cut rules split
  refine ⟨lead,first,w,stub,resolve,v,a,body,z,tail,rest,rfl,rfl,⟨front,?_,?_⟩,
    one,run,ok,call,last,?_,?_⟩
  · exact fun o m => h.readsWrites o (by simp only [List.mem_append];exact .inl (.inl (.inl m)))
  · exact fun e m => h.effects e (by simp only [List.mem_append];exact .inl (.inl (.inl m)))
  · exact fun o m => h.readsWrites o (by simp only [List.mem_append];exact .inl (.inl (.inr m)))
  · exact fun e m => h.effects e (by simp only [List.mem_append];exact .inl (.inl (.inr m)))

end Guarded

end Discv5.ShellReceive.MacOS
