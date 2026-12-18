import Proofs.Discv5HandleMessageX86_64Unique

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

variable {s t : Cpu}
variable {base stop : Address} {u : Cpu} {xs ys : List Access}


theorem Replay.split_at (left : Replay base stop s xs t) (n : Nat) (size : n ≤ xs.length) :
    ∃ mid, Replay base stop s (xs.take n) mid ∧ Replay base stop mid (xs.drop n) t := by
  induction left generalizing n with
  | done =>
    have : n = 0 := by simp_all
    subst n
    exact ⟨_,.done _,.done _⟩
  | next live inside fetched tail ih =>
    cases n with
    | zero =>
      rw [List.take_zero,List.drop_zero]
      exact ⟨_,.done _,.next live inside fetched tail⟩
    | succ n =>
      obtain ⟨mid,head,rest⟩ := ih n (Nat.le_of_succ_le_succ size)
      exact ⟨mid,.next live inside fetched head,rest⟩

theorem Replay.return_length (left : Replay base stop s xs t)
    (right : Replay base stop s ys u) (last : t.rip = stop) : ys.length ≤ xs.length := by
  apply Nat.le_of_not_gt
  intro more
  obtain ⟨mid,head,rest⟩ := right.split_at xs.length (by omega)
  have len : xs.length = (ys.take xs.length).length := by rw [List.length_take]; omega
  obtain ⟨e,_⟩ := left.segment_unique head len
  subst mid
  have positive : 0 < (ys.drop xs.length).length := by rw [List.length_drop]; omega
  generalize ys.drop xs.length = zs at rest positive
  cases rest with
  | done => contradiction
  | next live inside fetched _ => exact inside last

theorem Replay.return_unique (left : Replay base stop s xs t)
    (right : Replay base stop s ys u) (atLeft : t.rip = stop) (atRight : u.rip = stop) :
    t = u ∧ xs = ys :=
  left.segment_unique right (Nat.le_antisymm (right.return_length left atRight)
    (left.return_length right atLeft))

end Discv5.HandleMessage.X86_64
