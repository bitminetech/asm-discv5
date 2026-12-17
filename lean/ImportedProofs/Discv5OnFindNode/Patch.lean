import ImportedProofs.Discv5OnFindNode.Loans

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

open NodesPack (outer Unchanged)

variable {code : Address → Prop} {w : Word} {ds : List Nat} {ys : List Selector}

/-- A physical write can affect virtual aliases outside the borrow. Only
    observations in the caller's footprint are carried across the store. -/
structure Patch (l : Layout) (code : Address → Prop) (q w : Word) (m n : Memory) : Prop where
  value : n.read64 q = w
  outside : ∀ b, footprint l code b → ¬ (Region.mk q 8).Contains b → n.read8 b = m.read8 b

theorem Patch.realize (h : Patch l code q w m n) (g : Bounds l code)
    (valid : (Region.mk q 8).Valid) :
    ∃ t, Write q w m t ∧ Setup l code t n := by
  classical
  let t := Memory.ofFn (fun b => if (Region.mk q 8).Contains b then n.read8 b else m.read8 b)
  have hit (b) (inside : (Region.mk q 8).Contains b) : t.read8 b = n.read8 b := by
    change (if (Region.mk q 8).Contains b then n.read8 b else m.read8 b) = _
    rw [if_pos inside]
  have free (b) (miss : ¬ (Region.mk q 8).Contains b) : t.read8 b = m.read8 b := by
    change (if (Region.mk q 8).Contains b then n.read8 b else m.read8 b) = _
    rw [if_neg miss]
  have same : SameBytes n t ⟨q,8⟩ := ⟨valid,hit⟩
  refine ⟨t,⟨(same.first (Nat.le_refl 8)).trans h.value,free⟩,?_⟩
  intro b loan
  by_cases inside : (Region.mk q 8).Contains b
  · exact (hit b inside).symm
  rw [free b inside]
  exact h.outside b (loan.elim (fun k => (g.held k).1) (fun k => (g.data k).1)) inside

theorem Patch.hold (h : Patch l code q w m n) (g : Bounds l code) (v : l.Valid d)
    (area : Within ⟨q,8⟩ (temporary l)) :
    ∀ b, borrow l code b → n.read8 b = m.read8 b := by
  obtain ⟨t,put,same⟩ := h.realize g area.1
  exact fun b hit => (same b (.inl hit)).trans (protected_store g v area put b hit)

theorem Patch.distance (g : Bounds l code) (v : l.Valid d) (room : ds.length < 16)
    (old : Distances l m ds) (put : Patch l code (distances l ds.length) w m n) :
    Distances l n (ds ++ [w.toNat]) ∧ Preserved l m n := by
  obtain ⟨t,edit,same⟩ := put.realize g (distance_in v room).1
  obtain ⟨ds',keep⟩ := push_distance v room old w edit
  exact ⟨Distances.keep v (by simp; omega) ds' (unchanged_scratch same.same v),
    keep.trans (unchanged_preserved same.same)⟩

theorem Patch.choice (g : Bounds l code) (v : l.Valid d) (bound : ds.length ≤ 16)
    (room : ys.length < 16) (orig : Distances l m ds) (old : Choices l m ys) (x : Selector)
    (put : Patch l code (selectorAt l ys.length) (selection l x) m n) :
    Distances l n ds ∧ Choices l n (ys ++ [x]) ∧ Preserved l m n := by
  obtain ⟨t,edit,same⟩ := put.realize g (selector_in v room).1
  obtain ⟨ds',ys',keep⟩ := push_choice v bound room orig old x edit
  have scratch := unchanged_scratch same.same v
  exact ⟨Distances.keep v bound ds' scratch,Choices.keep v (by simp; omega) ys' scratch,
    keep.trans (unchanged_preserved same.same)⟩

end Discv5.OnFindNode
