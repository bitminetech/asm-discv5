import Proofs.Discv5ShellReceiveMacOSChanges

namespace Discv5.ShellReceive.MacOS

/-- Byte changes confined to designated private storage. -/
def Confined (hidden : BitVec 64 → Prop) (writes : ByteEdits) :=
  ∀ w ∈ writes, hidden w.1

/-- Compare responses in order, keeping every boundary visible. -/
inductive Aligned {E : Type} (rel : E → E → Prop) : List E → List E → Prop
  | nil : Aligned rel [] []
  | cons {x y xs ys} : rel x y → Aligned rel xs ys → Aligned rel (x :: xs) (y :: ys)

namespace Series

variable {S O E : Type} {step : S → O → S → Prop} {act : S → E → List O → S → Prop}
  {hidden : BitVec 64 → Prop} {edit : ByteEdits → S → S}
  {protect : O → Prop} {grant : E → Prop} {rel : E → E → Prop}

/-- A native response can replace private bytes independently of the
previous response. Instruction observations stay fixed across the change. -/
structure Simulation (step : S → O → S → Prop) (act : S → E → List O → S → Prop)
    (hidden : BitVec 64 → Prop) (edit : ByteEdits → S → S)
    (protect : O → Prop) (grant : E → Prop) (rel : E → E → Prop) : Prop where
  block : ∀ {s xs t edits}, Retired step s xs t → (∀ o ∈ xs, protect o) →
    Confined hidden edits → Retired step (edit edits s) xs (edit edits t)
  call : ∀ {s e xs t edits other}, act s e xs t → grant e → Confined hidden edits → rel e other →
    ∃ writes, Confined hidden writes ∧ act (edit edits s) other xs (edit writes t)

theorem Simulation.run {s t : S} {xs : List O} {es fs : List E} {edits : ByteEdits}
    (rules : Simulation step act hidden edit protect grant rel)
    (h : Series step act s xs es t)
    (safe : ∀ o ∈ xs, protect o) (effects : ∀ e ∈ es, grant e)
    (same : Aligned rel es fs) (input : Confined hidden edits) :
    ∃ writes, Confined hidden writes ∧ Series step act (edit edits s) xs fs (edit writes t) := by
  induction h generalizing fs edits with
  | finish path =>
    cases same
    exact ⟨edits,input,.finish (rules.block path safe input)⟩
  | boundary front call _ ih =>
    cases same with
    | cons pair more =>
      obtain ⟨next,ok,changed⟩ := rules.call call (effects _ (List.mem_cons_self ..)) input pair
      obtain ⟨writes,out,tail⟩ := ih (fun _ m => safe _ (List.mem_append_right _ m))
        (fun _ m => effects _ (List.mem_cons_of_mem _ m)) more ok
      refine ⟨writes,out,.boundary (rules.block front ?_ input) changed tail⟩
      exact fun _ m => safe _ (List.mem_append_left _ (List.mem_append_left _ m))

end Series

end Discv5.ShellReceive.MacOS
