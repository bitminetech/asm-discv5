import ImportedProofs.Discv5OnFindNode.Nodes

namespace Discv5.OnFindNode
open RequestDispatch
open SendMessage (Layout Word Within offset_within)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open LogDistance (NodeId)

theorem word_octet (m : Memory) (q : Word) (k : Nat) (hk : k < 8) :
    (m.read64 q).extractLsb' (8*k) 8 = m.read8 (q+BitVec.ofNat 64 k) := by
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold Memory.read64 <;>
    repeat' first
      | rfl
      | rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
      | rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
      | rw [BitVec.extractLsb'_eq_self]

theorem Identified.word {m : Memory} {q : Word} {id : NodeId} (h : Identified m q id)
    (j : Nat) (hj : j < 4) :
    Arm64.rev64 (m.read64 (q+BitVec.ofNat 64 (8*j))) = id.extractLsb' ((3-j)*64) 64 := by
  have each (k : Nat) (hk : k < 8) :
      (m.read64 (q+BitVec.ofNat 64 (8*j))).extractLsb' (8*k) 8 =
      id.extractLsb' ((31-(8*j+k))*8) 8 := by
    rw [word_octet _ _ k hk,BitVec.add_assoc,← BitVec.ofNat_add]
    exact h _ (by omega)
  unfold Arm64.rev64
  have b0 := each 0 (by decide)
  have b1 := each 1 (by decide)
  have b2 := each 2 (by decide)
  have b3 := each 3 (by decide)
  have b4 := each 4 (by decide)
  have b5 := each 5 (by decide)
  have b6 := each 6 (by decide)
  have b7 := each 7 (by decide)
  simp only [Nat.reduceMul] at b0 b1 b2 b3 b4 b5 b6 b7
  rw [b0,b1,b2,b3,b4,b5,b6,b7]
  dsimp only
  iterate 7 rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by omega)]
  rw [show (31-(8*j+7))*8 = (3-j)*64 by omega]

theorem four_words (id : NodeId) :
    id.extractLsb' 192 64 ++ (id.extractLsb' 128 64 ++
      (id.extractLsb' 64 64 ++ id.extractLsb' 0 64)) = id := by
  iterate 3 rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide)]
  exact BitVec.extractLsb'_eq_self

theorem local_valid {l : Layout} {d : SendMessage.Input} (v : l.Valid d) :
    (Crypto.Baseline.Region.mk (l.state+72#64) 32).Valid :=
  (offset_within (off := 72) (n := 32) v.state.1 (by change 72+32 ≤ 245392; decide) (by decide)).1

theorem peer_valid {l : Layout} {d : SendMessage.Input} (v : l.Valid d)
    {j : Nat} (fit : j < 442) :
    (Crypto.Baseline.Region.mk (memberAt l j) 32).Valid := by
  rw [member_eq]
  have h := (node_in v fit).1
  change (nodeArea l j).base.toNat + 448 ≤ 2^64 at h
  change (nodeArea l j).base.toNat + 32 ≤ 2^64
  omega

end Discv5.OnFindNode
