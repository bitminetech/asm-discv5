import ImportedProofs.Discv5NodesPack.Restart
import ImportedProofs.Discv5NodesSend.Borrow

namespace Discv5.NodesPack
open SendMessage
open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes Bytes)
open Layout (atOffset)

set_option maxRecDepth 22000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {m n : Memory}

open NodesSend (Record Request Borrow Parsed selectorAt)
open Copy.ARM64 (readBytes_length)

variable {r : Request} {rec : Record}

/-- The selected ENRs are borrowed from the local record or routing slots.
    Neither the random cursor nor a writable session may alias their storage. -/
def Independent (l : Layout) (rec : Record) : Prop :=
  let len : Region := ⟨rec.lenAddr l,8⟩
  let data : Region := ⟨rec.ptr l,300⟩
  len.Disjoint l.cursor ∧ len.Disjoint l.sessionArea ∧
    data.Disjoint l.cursor ∧ data.Disjoint l.sessionArea

def Stable (l : Layout) (m n : Memory) :=
  ∀ q, SendMessage.Retained l q → n.read8 q = m.read8 q

theorem Stable.prefixBytes (h : Stable l m n) (v : l.Valid i) :
    SameBytes m n (workPrefix l) := by
  have sub : Within (workPrefix l) l.scratch :=
    offset_within v.scratch.1 (by have := v.room; omega) (by decide)
  refine ⟨sub.1,?_⟩
  intro q hit
  apply h _ ⟨sub.2 q hit,.inl ?_⟩
  have top := hit.2
  simp only [workPrefix,atOffset,BitVec.add_zero] at top
  omega

theorem Stable.selector (h : Stable l m n) (v : l.Valid i) {j : Nat} (fit : j < 16) :
    n.read64 (selectorAt l j) = m.read64 (selectorAt l j) := by
  have bound : 13408+j*8+8 ≤ l.scratch.bytes := by have := v.room; omega
  have sub := offset_within v.scratch.1 bound (by decide)
  have same : SameBytes m n (atOffset l.scratch (13408+j*8) 8) := by
    refine ⟨sub.1,?_⟩
    intro q hit
    apply h _ ⟨sub.2 q hit,.inr ?_⟩
    have base := offset_nat v.scratch.1 bound (by decide)
    have lo := hit.1
    omega
  rw [NodesSend.selector_eq]
  exact same.first (Nat.le_refl 8)

theorem Stable.parsed (h : Stable l m n) (v : l.Valid i)
    (ready : Ready r) (old : Parsed m l r) : Parsed n l r := by
  have same := h.prefixBytes v
  constructor
  · have eq := (work_field same (k := 72) (by decide)).first (Nat.le_refl 8)
    exact (congrArg BitVec.toNat eq).trans old.size
  · apply Eq.trans _ old.bytes
    apply List.ext_getElem
    · rw [readBytes_length,readBytes_length]
    intro j hj _
    rw [readBytes_length] at hj
    rw [Reply.read_index _ _ _ _ hj,Reply.read_index _ _ _ _ hj]
    have hit := work_field same (k := 64) (len := 8) (by decide)
    exact hit.octet j (by have := ready.idSize; change j < 8; omega)

theorem borrow_after (v : l.Valid i) (b : Borrow l m rec) (ok : rec.Canonical)
    (out : Functional l i m n) (sep : Independent l rec) : Borrow l n rec := by
  obtain ⟨a,d⟩ := b.grants v
  have len := session_frame v out.state a sep.1 sep.2.1
  have src := session_frame v out.state d sep.2.2.1 sep.2.2.2
  refine ⟨b.slot,(len.first (Nat.le_refl 8)).trans b.length,Eq.trans ?_ b.data⟩
  apply List.ext_getElem
  · rw [readBytes_length,readBytes_length]
  intro k hk _
  rw [readBytes_length] at hk
  rw [Reply.read_index _ _ _ _ hk,Reply.read_index _ _ _ _ hk]
  exact src.octet k (Nat.lt_of_lt_of_le hk ok.2)

theorem source_after (v : l.Valid i) (ready : Ready r) (src : NodesSend.Source m l r)
    (sep : ∀ x ∈ r.records, Independent l x) (out : Functional l i m n)
    (same : Stable l m n) : NodesSend.Source n l r := by
  refine ⟨src.range,?_,fun x hx => borrow_after v (src.records x hx) (ready.canonical x hx)
    out (sep x hx)⟩
  intro k hk
  have fit : r.start + k < 16 := by have := src.range; unfold Request.stop at this; omega
  exact (same.selector v fit).trans (src.selected k hk)

end Discv5.NodesPack
