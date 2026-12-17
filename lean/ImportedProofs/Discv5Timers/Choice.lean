import ImportedProofs.Discv5Timers.Stride

namespace Discv5.Timers

def bestAddress (table : Word) : Option Nat → Word
  | none => 0
  | some k => entryAt table 448 k

def bestBefore (i : Input) (table : Word) (j : Nat) :=
  bestAddress table (oldest i j)

theorem previous_small {i : Input} {j k : Nat} (h : oldest i j = some k) :
    k < j := (selected_first h).1

theorem no_previous {i : Input} {table : Word} {j : Nat}
    (valid : ∀ k < j, entryAt table 448 k ≠ 0) :
    bestBefore i table j = 0 ↔ oldest i j = none := by
  unfold bestBefore
  cases e : oldest i j with
  | none => simp [bestAddress]
  | some k => exact ⟨fun h => (valid k (previous_small e) h).elim,fun h => by cases h⟩

theorem skip_peer {i : Input} (table : Word) {j : Nat} (h : ¬ (i.peer j).due i.now) :
    bestBefore i table (j+1) = bestBefore i table j := by
  rw [bestBefore,oldest,select.eq_def,if_neg h]
  rfl

theorem choose_first {i : Input} (table : Word) {j : Nat}
    (due : (i.peer j).due i.now) (hit : oldest i j = none) :
    bestBefore i table (j+1) = entryAt table 448 j := by
  rw [bestBefore,oldest,select.eq_def,if_pos due,hit]
  rfl

theorem choose_earlier {i : Input} (table : Word) {j k : Nat}
    (due : (i.peer j).due i.now) (hit : oldest i j = some k) (better : earlier i j k) :
    bestBefore i table (j+1) = entryAt table 448 j := by
  rw [bestBefore,oldest,select.eq_def,if_pos due,hit]
  exact congrArg (bestAddress table) (if_pos better)

theorem keep_old {i : Input} (table : Word) {j k : Nat}
    (due : (i.peer j).due i.now) (hit : oldest i j = some k) (later : ¬ earlier i j k) :
    bestBefore i table (j+1) = entryAt table 448 k := by
  rw [bestBefore,oldest,select.eq_def,if_pos due,hit]
  exact congrArg (bestAddress table) (if_neg later)

end Discv5.Timers
