import Proofs.Discv5ShellReceiveMacOSRetirement

namespace Discv5.ShellReceive.MacOS

/-- The schedule records completed boundary actions. A prefix can end at
any machine instruction, including the point just before a native reply. -/
inductive Series {S O A : Type} (step : S → O → S → Prop)
    (act : S → A → List O → S → Prop) : S → List O → List A → S → Prop where
  | finish {s t xs} (run : Retired step s xs t) : Series step act s xs [] t
  | boundary {s u v t xs ys zs a rest} (front : Retired step s xs u)
      (effect : act u a ys v) (tail : Series step act v zs rest t) :
      Series step act s (xs ++ ys ++ zs) (a :: rest) t

namespace Series

variable {S O A : Type} {step : S → O → S → Prop} {act : S → A → List O → S → Prop}
    {s t u : S} {xs ys : List O} {first last : List A}

structure Rules (step : S → O → S → Prop) (act : S → A → List O → S → Prop) : Prop where
  single : Retired.Unique step
  separate : ∀ {s e xs t}, act s e xs t → Retired.Outside step s
  unique : ∀ {s e xs ys t u}, act s e xs t → act s e ys u → xs = ys ∧ t = u

theorem prepend (a : Retired step s xs t) (b : Series step act t ys last u) :
    Series step act s (xs ++ ys) last u := by
  cases b with
  | finish run => exact .finish (a.append run)
  | boundary front effect tail =>
    simpa only [List.append_assoc] using boundary (a.append front) effect tail

theorem append (a : Series step act s xs first t) (b : Series step act t ys last u) :
    Series step act s (xs ++ ys) (first ++ last) u := by
  induction a with
  | finish run => exact prepend run b
  | boundary front effect _ ih =>
    simpa only [List.append_assoc, List.cons_append] using boundary front effect (ih b)

theorem one {e : A} (a : act s e xs t) : Series step act s xs [e] t := by
  simpa only [List.nil_append,List.append_nil] using
    boundary (step := step) (.done s) a (.finish (.done t))

theorem bounded (rules : Rules step act) (a : Series step act s xs first t)
    (b : Series step act s ys last u) (endAt : Retired.Outside step u)
    (fits : ∃ rest, last = first ++ rest) :
    ∃ suffix remaining, ys = xs ++ suffix ∧ last = first ++ remaining ∧
      Series step act t suffix remaining u := by
  obtain ⟨more,rfl⟩ := fits
  induction a generalizing ys with
  | finish lead =>
    cases b with
    | finish full =>
      obtain ⟨_,suffix,h,tail⟩ := Retired.bounded (step := step) rules.single lead full endAt
      exact ⟨suffix,[],h,rfl,.finish tail⟩
    | boundary full effect back =>
      obtain ⟨_,suffix,h,tail⟩ :=
        Retired.bounded (step := step) rules.single lead full (rules.separate effect)
      exact ⟨_,_,by simp only [h,List.append_assoc],rfl,.boundary tail effect back⟩
  | boundary lead effect _ ih =>
    cases b with
    | boundary full response back =>
      obtain ⟨rfl,rfl⟩ := Retired.unique (step := step) rules.single lead full
        (rules.separate effect) (rules.separate response)
      obtain ⟨rfl,rfl⟩ := rules.unique effect response
      obtain ⟨suffix,rest,eq,actions,run⟩ := ih back
      exact ⟨suffix,rest,by simp only [eq,List.append_assoc],congrArg (List.cons _) actions,run⟩

theorem unique (rules : Rules step act) (a : Series step act s xs first t)
    (b : Series step act s ys first u)
    (left : Retired.Outside step t) (right : Retired.Outside step u) : xs = ys ∧ t = u := by
  obtain ⟨suffix,rest,rfl,eq,run⟩ := bounded rules a b right ⟨[],(List.append_nil _).symm⟩
  have empty : rest = [] := by simpa using congrArg List.length eq.symm
  subst rest
  cases run with
  | finish trail =>
    obtain ⟨rfl,rfl⟩ := Retired.unique (step := step) rules.single (.done t) trail left right
    exact ⟨(List.append_nil _).symm,rfl⟩

end Series

end Discv5.ShellReceive.MacOS
