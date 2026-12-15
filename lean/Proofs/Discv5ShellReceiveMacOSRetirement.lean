import Proofs.Discv5ShellReceiveMacOSImports

namespace Discv5.ShellReceive.MacOS

/-- A finite sequence of machine steps between two boundary actions. -/
inductive Retired {S O : Type} (step : S → O → S → Prop) : S → List O → S → Prop where
  | done (s) : Retired step s [] s
  | next {s u t o tr} (first : step s o u) (rest : Retired step u tr t) :
      Retired step s (o :: tr) t

namespace Retired

variable {S O : Type} {step : S → O → S → Prop} {s u t : S} {xs ys : List O}

def Unique (step : S → O → S → Prop) :=
  ∀ {s u v x y}, step s x u → step s y v → x = y ∧ u = v

def Outside (step : S → O → S → Prop) (s : S) := ∀ {o v}, step s o v → False

theorem append (a : Retired step s xs u) (b : Retired step u ys t) :
    Retired step s (xs ++ ys) t := by
  induction a with
  | done => exact b
  | next h _ ih => exact .next h (ih b)

theorem cut (a : Retired step s xs t) (n : Nat) :
    ∃ u, Retired step s (xs.take n) u ∧ Retired step u (xs.drop n) t := by
  induction a generalizing n with
  | done => simp only [List.take_nil, List.drop_nil]; exact ⟨_,.done _,.done _⟩
  | next h tail ih =>
    cases n with
    | zero => exact ⟨_,.done _,.next h tail⟩
    | succ n =>
      obtain ⟨v,front,back⟩ := ih n
      exact ⟨v,.next h front,back⟩

theorem initial (det : Unique step) (a : Retired step s xs u)
    (b : Retired step s ys t) (n : xs.length ≤ ys.length) :
    ∃ tail, ys = xs ++ tail ∧ Retired step u tail t := by
  induction a generalizing ys with
  | done => exact ⟨_,rfl,b⟩
  | next h _ ih =>
    cases b with
    | done => simp at n
    | next g rest =>
      obtain ⟨rfl,rfl⟩ := det h g
      obtain ⟨tail,rfl,back⟩ := ih rest (Nat.le_of_succ_le_succ n)
      exact ⟨tail,rfl,back⟩

theorem same_length (det : Unique step) (a : Retired step s xs u)
    (b : Retired step s ys t) (n : xs.length = ys.length) : xs = ys ∧ u = t := by
  obtain ⟨tail,rfl,back⟩ := initial (step := step) det a b (Nat.le_of_eq n)
  have empty : tail = [] := by simpa using n.symm
  subst tail
  cases back
  exact ⟨(List.append_nil _).symm,rfl⟩

theorem bounded (det : Unique step) (a : Retired step s xs u) (b : Retired step s ys t)
    (last : Outside step t) : xs.length ≤ ys.length ∧
      ∃ tail, ys = xs ++ tail ∧ Retired step u tail t := by
  suffices n : xs.length ≤ ys.length from ⟨n,initial (step := step) det a b n⟩
  by_cases short : xs.length ≤ ys.length
  · exact short
  obtain ⟨tail,rfl,back⟩ := initial (step := step) det b a (by omega)
  cases back with
  | done => simp
  | next h => exact (last h).elim

theorem unique (det : Unique step) (a : Retired step s xs u) (b : Retired step s ys t)
    (left : Outside step u) (right : Outside step t) : xs = ys ∧ u = t :=
  same_length (step := step) det a b (Nat.le_antisymm (bounded (step := step) det a b right).1 (bounded (step := step) det b a left).1)

end Retired

end Discv5.ShellReceive.MacOS
