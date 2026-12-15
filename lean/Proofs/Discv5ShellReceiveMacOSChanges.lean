import Proofs.Discv5ShellReceiveMacOSSeriesCut

namespace Discv5.ShellReceive.MacOS

abbrev ByteEdits := List (BitVec 64 × BitVec 8)

namespace ByteEdits

def applyTo {S : Type} (put : S → BitVec 64 → BitVec 8 → S) (writes : ByteEdits) (s : S) :=
  writes.foldl (fun t w => put t w.1 w.2) s

variable {S : Type} {put : S → BitVec 64 → BitVec 8 → S}

theorem preserve {P : S → Prop} {s : S} {writes : ByteEdits} (h : P s)
    (ok : ∀ t, P t → ∀ w ∈ writes, P (put t w.1 w.2)) : P (writes.applyTo put s) := by
  induction writes generalizing s with
  | nil => exact h
  | cons w ws ih =>
    exact ih (ok s h w (List.mem_cons_self ..)) (fun t a b m => ok t a b (List.mem_cons_of_mem _ m))

theorem both {P : S → S → Prop} {s t : S} {writes : ByteEdits} (h : P s t)
    (ok : ∀ u v, P u v → ∀ w ∈ writes, P (put u w.1 w.2) (put v w.1 w.2)) :
    P (writes.applyTo put s) (writes.applyTo put t) := by
  induction writes generalizing s t with
  | nil => exact h
  | cons w ws ih =>
    exact ih (ok s t h w (List.mem_cons_self ..))
      (fun u v a b m => ok u v a b (List.mem_cons_of_mem _ m))

end ByteEdits

end Discv5.ShellReceive.MacOS
