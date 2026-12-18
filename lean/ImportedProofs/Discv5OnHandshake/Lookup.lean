import Reference.Discv5OnHandshake
import ImportedProofs.Discv5OnMessagePacket.Expiry

namespace Discv5.OnHandshake

open OnMessagePacket (Reusable ValidScan lookup_hit scan)
open ChallengeFind (expired search)
variable {i : Input} {j : Nat}

theorem probe_valid (i : Input) : ValidScan 0 0 32 (probe i) :=
  scan _ _ _ _ _ _ _ none ⟨by simp,fun _ => rfl⟩

theorem expired_only (slots : Nat → ChallengeFind.Slot) (peer address : Nat → Byte) (now : Word)
    (n start : Nat) (spare : Option (Nat × Word))
    (mem : j ∈ (search slots peer address now 0 n start spare).cleared) :
    expired now (slots j) = true := by
  induction n generalizing start spare with
  | zero => simp [search] at mem
  | succ n ih =>
    rw [search] at mem
    dsimp only at mem
    split at mem
    · rename_i stale
      rcases List.mem_cons.mp mem with eq | later
      · exact eq.symm ▸ stale
      · exact ih _ _ later
    · split at mem
      · contradiction
      · exact ih _ _ mem

theorem matching (hit : (probe i).selected = some j) :
    j < 32 ∧ Reusable (bytes i.sender) (bytes i.endpoint) i.now (i.challenges j) ∧
    j ∉ (probe i).cleared := by
  have live : Reusable (bytes i.sender) (bytes i.endpoint) i.now (i.challenges j) :=
    lookup_hit (slots := i.challenges) (peer := bytes i.sender) (address := bytes i.endpoint)
      (now := i.now) (n := 32) (start := 0) (spare := none) hit
  refine ⟨(probe_valid i).bound j hit,live,fun h => ?_⟩
  have gone := expired_only i.challenges (bytes i.sender) (bytes i.endpoint) i.now 32 0 none (j := j) h
  rw [live.1] at gone
  contradiction

theorem table_bound (hit : lookup i = some j) : j < 442 := by
  suffices ∀ n start, NodeFind.search (fun k => (i.table.slots k).findView)
      (bytes i.sender) start n = some j → j < start+n from this 442 0 hit
  intro n start
  induction n generalizing start with
  | zero => intro h; contradiction
  | succ n ih =>
    rw [NodeFind.search]
    split
    · intro h; cases h; omega
    · intro h; have := ih _ h; omega

end Discv5.OnHandshake
