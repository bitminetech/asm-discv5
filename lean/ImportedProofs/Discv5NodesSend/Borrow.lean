import ImportedProofs.Discv5NodesSend.Piece

namespace Discv5.NodesSend
open SendMessage (Layout Input Word Within offset_within offset_nat)
open Crypto.Baseline (Address Region)
open Copy.ARM64 (readBytes readBytes_length)
open PacketEncode (SameBytes)
open Arm64 (Memory)

variable {l : Layout} {i : Input} {m n t u : Memory} {r : Request} {code : Address → Prop}
  {rec : Record} {j : Nat}

theorem stable (g : Space l i r code) (save : SaveFrame l code m n) (same : PartialFrame l code r n t) :
    Reply.Stable l m t := by
  apply protected_data g
  intro q d f st free
  exact (same _ f st free).trans (save _ f (g.data d).2.1)

theorem CallFrame.trans (x : CallFrame l code n t) (y : CallFrame l code t u) :
    CallFrame l code n u := fun q f a => (y q f a).trans (x q f a)

theorem CallFrame.saved (g : Space l i r code) (x : CallFrame l code n t) :
    SameBytes n t (outer l) := by
  refine ⟨g.outer_valid,?_⟩
  intro q h
  obtain ⟨f,a,_⟩ := g.text (.inr h)
  exact x q f a

theorem CallFrame.image (g : Space l i r code) (save : SaveFrame l code m n) (x : CallFrame l code n t)
    (q : Address) (hit : code q) : t.read8 q = m.read8 q := by
  obtain ⟨f,a,_⟩ := g.text (.inl hit)
  exact (x q f a).trans (save q f (g.separate _ hit))

theorem selector_eq (l : Layout) (j : Nat) :
    selectorAt l j = l.scratch.base + BitVec.ofNat 64 (13408 + j * 8) := by
  rw [selectorAt,BitVec.shiftLeft_eq_mul_twoPow,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.add_assoc]
  rfl

theorem selector_area (g : Space l i r code) (fit : j < 16) :
    Within ⟨selectorAt l j,8⟩ l.scratch := by
  rw [selector_eq]
  exact offset_within (off := 13408 + j * 8) (n := 8) g.inner.valid.scratch.1
    (by have := g.inner.valid.room; omega) (by decide)

theorem selector_late (g : Space l i r code) (fit : j < 16) {q}
    (hit : (⟨selectorAt l j,8⟩ : Region).Contains q) :
    ¬ (Reply.fields l (response r)).Contains q := by
  have pos : (selectorAt l j).toNat = l.scratch.base.toNat + (13408 + j * 8) := by
    rw [selector_eq]
    exact offset_nat (off := 13408 + j*8) (n := 8) g.inner.valid.scratch.1
      (by have := g.inner.valid.room; omega) (by decide)
  have low : (selectorAt l j).toNat ≤ q.toNat := hit.1
  intro written
  have h : q.toNat < (Reply.payload l).base.toNat + (response r).payload.length := written.2
  have := g.inner.limit.2
  rw [g.start] at h
  omega

theorem Borrow.grants (v : l.Valid i) (b : Borrow l m rec) :
    Within ⟨rec.lenAddr l,8⟩ l.stateArea ∧ Within ⟨rec.ptr l,300⟩ l.stateArea := by
  by_cases zero : rec.selector = 0#64
  · simp only [Record.lenAddr,Record.ptr,Record.base,if_pos zero]
    exact ⟨offset_within (off := 184) (n := 8) v.state.1 (by simp [Layout.stateArea]) (by decide),
      offset_within (off := 192) (n := 300) v.state.1 (by simp [Layout.stateArea]) (by decide)⟩
  · have h := b.slot zero
    simp only [Record.lenAddr,Record.ptr,Record.base,if_neg zero]
    exact ⟨(offset_within (off := 136) (n := 8) h.1 (by simp) (by decide)).trans h,
      (offset_within (off := 144) (n := 300) h.1 (by simp) (by decide)).trans h⟩

theorem Borrow.keep (v : l.Valid i) (b : Borrow l m rec) (ok : rec.Canonical)
    (same : SameBytes m n l.stateArea) : Borrow l n rec := by
  obtain ⟨a,d⟩ := b.grants v
  have len : SameBytes m n ⟨rec.lenAddr l,8⟩ := ⟨a.1,fun q h => same.byte q (a.2 q h)⟩
  have src : SameBytes m n ⟨rec.ptr l,300⟩ := ⟨d.1,fun q h => same.byte q (d.2 q h)⟩
  refine ⟨b.slot,(len.first (Nat.le_refl 8)).trans b.length,Eq.trans ?_ b.data⟩
  apply List.ext_getElem
  · rw [readBytes_length,readBytes_length]
  intro k hk _
  rw [readBytes_length] at hk
  rw [Reply.read_index _ _ _ _ hk,Reply.read_index _ _ _ _ hk]
  exact src.octet k (Nat.lt_of_lt_of_le hk ok.2)

theorem Source.keep (g : Space l i r code) (input : Source m l r) (save : SaveFrame l code m n)
    (same : PartialFrame l code r n t) : Source t l r := by
  refine ⟨input.range,?_,fun x hx => (input.records x hx).keep g.inner.valid
    (g.valid.canonical x hx) (stable g save same).state⟩
  intro k hk
  have fit : r.start + k < 16 := by have := input.range; unfold Request.stop at this; omega
  have part := selector_area g fit
  have unchanged : SameBytes m t ⟨selectorAt l (r.start+k),8⟩ := by
    refine ⟨part.1,?_⟩
    intro q hit
    obtain ⟨area,top,stack⟩ := g.data (.inr (.inl (part.2 _ hit)))
    exact (same _ area stack (selector_late g fit hit)).trans (save _ area top)
  exact (unchanged.first (Nat.le_refl 8)).trans (input.selected k hk)

end Discv5.NodesSend
