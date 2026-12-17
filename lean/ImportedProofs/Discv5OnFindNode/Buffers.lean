import ImportedProofs.Discv5OnFindNode.Route
import ImportedProofs.Discv5NodesPack.Frame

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

def temporary (l : Layout) := atOffset l.scratch 13280 256

def Preserved (l : Layout) (m n : Memory) :=
  ∀ q, Reply.Data l q → ¬ (temporary l).Contains q → n.read8 q = m.read8 q

def Write (q v : Word) (m n : Memory) :=
  n.read64 q = v ∧ ∀ p, ¬ (Region.mk q 8).Contains p → n.read8 p = m.read8 p

def Stored {α : Type} (m : Memory) (base : Nat → Word) (encode : α → Word) (xs : List α) :=
  ∀ j (h : j < xs.length), m.read64 (base j) = encode xs[j]

abbrev Distances (l : Layout) (m : Memory) (ds : List Nat) :=
  Stored m (distances l) (BitVec.ofNat 64) ds

abbrev Choices (l : Layout) (m : Memory) (ys : List Selector) :=
  Stored m (selectorAt l) (selection l) ys

theorem distance_eq (l : Layout) (j : Nat) :
    distances l j = l.scratch.base + BitVec.ofNat 64 (13280 + j*8) := by
  rw [distances,BitVec.shiftLeft_eq_mul_twoPow,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_assoc]
  rfl

theorem temporary_in (v : l.Valid d) : Within (temporary l) l.scratch :=
  offset_within v.scratch.1 (by have := v.room; omega) (by decide)

theorem cell_in (v : l.Valid d) {off : Nat} (lo : 13280 ≤ off) (hi : off+8 ≤ 13536) :
    Within (atOffset l.scratch off 8) (temporary l) := by
  have room := v.room
  have fit : off+8 ≤ l.scratch.bytes := by omega
  have base := offset_nat v.scratch.1 fit (by decide)
  have tmp := offset_nat v.scratch.1 (off := 13280) (n := 256) (by omega) (by decide)
  refine ⟨(offset_within v.scratch.1 fit (by decide)).1,?_⟩
  intro x hx
  unfold temporary Region.Contains
  unfold Region.Contains at hx
  have eight : (atOffset l.scratch off 8).bytes = 8 := rfl
  have width : (atOffset l.scratch 13280 256).bytes = 256 := rfl
  omega

theorem distance_in (v : l.Valid d) (fit : j < 16) :
    Within ⟨distances l j,8⟩ (temporary l) := by
  rw [distance_eq]
  exact cell_in v (off := 13280+j*8) (by omega) (by omega)

theorem selector_in (v : l.Valid d) (fit : j < 16) :
    Within ⟨selectorAt l j,8⟩ (temporary l) := by
  rw [NodesSend.selector_eq]
  exact cell_in v (off := 13408+j*8) (by omega) (by omega)

theorem Preserved.refl (l : Layout) (m : Memory) : Preserved l m m := fun _ _ _ => rfl

theorem Preserved.trans (a : Preserved l m n) (b : Preserved l n t) : Preserved l m t :=
  fun q h skip => (b q h skip).trans (a q h skip)

theorem Preserved.reply (h : Preserved l m n) (v : l.Valid d) : Reply.Stable l m n := by
  have sub := temporary_in v
  have pre : Within (workPrefix l) l.scratch :=
    offset_within v.scratch.1 (by have := v.room; omega) (by decide)
  have apart : (workPrefix l).Disjoint (temporary l) :=
    offsets_apart v.scratch.1 (by decide) (by have := v.room; omega) (by decide) (by decide)
  exact ⟨⟨v.state.1,fun p hp => h p (.inl hp) (fun hit => v.stateScratch p ⟨hp,sub.2 p hit⟩)⟩,
    ⟨pre.1,fun p hp => h p (.inr (.inl (pre.2 p hp))) (fun hit => apart p ⟨hp,hit⟩)⟩,
    ⟨v.actions.1,fun p hp => h p (.inr (.inr hp)) (fun hit => v.scratchActions p ⟨sub.2 p hit,hp⟩)⟩⟩

theorem Preserved.work (h : Preserved l m n) (v : l.Valid d) {off size : Nat}
    (fit : off + size ≤ l.scratch.bytes) (pos : 0 < size)
    (out : off + size ≤ 13280 ∨ 13536 ≤ off) : SameBytes m n (atOffset l.scratch off size) := by
  have area := offset_within v.scratch.1 fit pos
  have sep : (atOffset l.scratch off size).Disjoint (temporary l) := by
    rcases out with low | high
    · exact offsets_apart v.scratch.1 low (by have := v.room; omega) pos (by decide)
    · exact SendMessage.disjoint_flip (offsets_apart v.scratch.1 high fit (by decide) pos)
  exact ⟨area.1,fun p hp => h p (.inr (.inl (area.2 p hp))) (fun hit => sep p ⟨hp,hit⟩)⟩

theorem Write.preserved {w : Word} (h : Write q w m n)
    (sub : Within ⟨q,8⟩ (temporary l)) : Preserved l m n :=
  fun p _ skip => h.2 p (fun hp => skip (sub.2 p hp))

theorem Write.same {w : Word} (h : Write q w m n) {r : Region} (valid : r.Valid)
    (sep : r.Disjoint ⟨q,8⟩) : SameBytes m n r :=
  ⟨valid,fun p hp => h.2 p (fun hit => sep p ⟨hp,hit⟩)⟩

end Discv5.OnFindNode
