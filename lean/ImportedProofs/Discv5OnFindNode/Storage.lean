import ImportedProofs.Discv5OnFindNode.Buffers

namespace Discv5.OnFindNode
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open SendMessage (Word Layout)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

open SendMessage (Within offset_within offsets_apart offset_nat workPrefix)
open SendMessage.Layout (atOffset)
open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes)
open Arm64 (Memory)
open NodesSend (selectorAt)

variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n t : Memory}
  {q : Word} {k j : Nat}

variable {α : Type} {cell : Nat → Word} {encode : α → Word} {xs : List α}

theorem empty (m : Memory) (cell : Nat → Word) (encode : α → Word) :
    Stored m cell encode [] := by
  intro j h
  exact False.elim (Nat.not_lt_zero _ h)

theorem Stored.keep (h : Stored m cell encode xs)
    (same : ∀ j < xs.length, n.read64 (cell j) = m.read64 (cell j)) :
    Stored n cell encode xs := fun j hj => (same j hj).trans (h j hj)

theorem Stored.extend (h : Stored m cell encode xs) {x : α}
    (put : Write (cell xs.length) (encode x) m n)
    (valid : ∀ j < xs.length, (Region.mk (cell j) 8).Valid)
    (sep : ∀ j < xs.length, (Region.mk (cell j) 8).Disjoint ⟨cell xs.length,8⟩) :
    Stored n cell encode (xs ++ [x]) := by
  intro j hj
  by_cases lt : j < xs.length
  · rw [List.getElem_append_left lt]
    exact ((put.same (valid j lt) (sep j lt)).first (Nat.le_refl 8)).trans (h j lt)
  · rw [List.length_append,List.length_cons,List.length_nil] at hj
    have eq : j = xs.length := by omega
    subst j
    simpa using put.1

theorem distance_apart (v : l.Valid d) (lt : j < k) (fit : k < 16) :
    (Region.mk (distances l j) 8).Disjoint ⟨distances l k,8⟩ := by
  rw [distance_eq,distance_eq]
  exact offsets_apart v.scratch.1 (off := 13280+j*8) (other := 13280+k*8) (n := 8) (size := 8)
    (by omega) (by have := v.room; omega) (by decide) (by decide)

theorem selector_apart (v : l.Valid d) (lt : j < k) (fit : k < 16) :
    (Region.mk (selectorAt l j) 8).Disjoint ⟨selectorAt l k,8⟩ := by
  rw [NodesSend.selector_eq,NodesSend.selector_eq]
  exact offsets_apart v.scratch.1 (off := 13408+j*8) (other := 13408+k*8) (n := 8) (size := 8)
    (by omega) (by have := v.room; omega) (by decide) (by decide)

theorem arrays_apart (v : l.Valid d) (fit : j < 16) (room : k < 16) :
    (Region.mk (distances l j) 8).Disjoint ⟨selectorAt l k,8⟩ := by
  rw [distance_eq,NodesSend.selector_eq]
  exact offsets_apart v.scratch.1 (off := 13280+j*8) (other := 13408+k*8) (n := 8) (size := 8)
    (by omega) (by have := v.room; omega) (by decide) (by decide)

variable {ds : List Nat} {ys : List Selector}

theorem push_distance (v : l.Valid d) (room : ds.length < 16) (old : Distances l m ds)
    (w : Word) (put : Write (distances l ds.length) w m n) :
    Distances l n (ds ++ [w.toNat]) ∧ Preserved l m n := by
  refine ⟨old.extend ?_ (fun j hj => (distance_in v (Nat.lt_trans hj room)).1)
    (fun j hj => distance_apart v hj room),put.preserved (distance_in v room)⟩
  simpa using put

theorem push_choice (v : l.Valid d) (bound : ds.length ≤ 16) (room : ys.length < 16)
    (orig : Distances l m ds) (old : Choices l m ys) (x : Selector)
    (put : Write (selectorAt l ys.length) (selection l x) m n) :
    Distances l n ds ∧ Choices l n (ys ++ [x]) ∧ Preserved l m n := by
  refine ⟨orig.keep ?_,old.extend put (fun j hj => (selector_in v (Nat.lt_trans hj room)).1)
    (fun j hj => selector_apart v hj room),put.preserved (selector_in v room)⟩
  intro j hj
  have ok := Nat.lt_of_lt_of_le hj bound
  exact (put.same (distance_in v ok).1 (arrays_apart v ok room)).first (Nat.le_refl 8)

theorem Distances.keep {l : Layout} (v : l.Valid d) (bound : ds.length ≤ 16)
    (orig : Distances l m ds) (same : SameBytes m n l.scratch) : Distances l n ds := by
  apply Stored.keep orig
  intro j fit
  have sub := (distance_in v (Nat.lt_of_lt_of_le fit bound)).trans (temporary_in v)
  exact (same.inside sub).first (Nat.le_refl 8)

theorem Choices.keep {l : Layout} (v : l.Valid d) (bound : ys.length ≤ 16)
    (orig : Choices l m ys) (same : SameBytes m n l.scratch) : Choices l n ys := by
  apply Stored.keep orig
  intro j fit
  have sub := (selector_in v (Nat.lt_of_lt_of_le fit bound)).trans (temporary_in v)
  exact (same.inside sub).first (Nat.le_refl 8)

end Discv5.OnFindNode
