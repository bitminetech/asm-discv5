import ImportedProofs.Discv5RequestDispatch.Edit
import ImportedProofs.Discv5RequestStart.Record

namespace Discv5.RequestStart
open RequestDispatch
open SendMessage (Layout Word Input)
open Arm64 (Memory)
open PacketEncode (SameBytes Bytes)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open Crypto.Baseline (Region Address)
open SendMessage (Within offset_within)
open Reply (footprint)

def headBytes (l : Layout) (j : Fin 32) : Region := ⟨(record l j.val).base,104⟩

structure Source (l : Layout) (code : Address → Prop) (q : Word) : Prop where
  valid : (⟨q,104⟩ : Region).Valid
  area : ∀ x, (⟨q,104⟩ : Region).Contains x → footprint l code x
  free : ∀ x, (⟨q,104⟩ : Region).Contains x → ¬ l.stack.Contains x
  table : (⟨q,104⟩ : Region).Disjoint (requestTable l)

structure Cleared (l : Layout) (code : Address → Prop) (j : Fin 32) (m n : Memory) : Prop where
  changed : Edit l code (record l j.val) m n
  zero : ∀ x, (record l j.val).Contains x → n.read8 x = 0

structure Prepared (l : Layout) (code : Address → Prop) (j : Fin 32) (q : Word)
    (m n : Memory) : Prop where
  changed : Edit l code (record l j.val) m n
  node : ∀ k < 104, n.read8 ((record l j.val).base+BitVec.ofNat 64 k) = m.read8 (q+BitVec.ofNat 64 k)
  zero : ∀ k, 104 ≤ k → k < 152 → n.read8 ((record l j.val).base+BitVec.ofNat 64 k) = 0

variable {l : Layout} {i : Input} {code : Address → Prop} {m n t u : Memory} {j : Fin 32} {q : Word}

theorem atByte {r : Region} (v : r.Valid) {k : Nat} (lt : k < r.bytes) :
    (r.base+BitVec.ofNat 64 k).toNat = r.base.toNat+k := by
  unfold Region.Valid at v
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]

theorem byte_in {r : Region} (v : r.Valid) {k : Nat} (lt : k < r.bytes) :
    r.Contains (r.base+BitVec.ofNat 64 k) := by
  rw [Region.Contains,atByte v lt]
  omega

theorem head_in (v : l.Valid i) (j : Fin 32) : Within (headBytes l j) (record l j.val) := by
  have slot := (record_inside v j.isLt).1
  have h := offset_within slot (off := 0) (n := 104) (by change 0+104 ≤ 152; decide) (by decide)
  simpa only [SendMessage.Layout.atOffset,BitVec.ofNat_eq_ofNat,BitVec.add_zero,headBytes] using h

theorem Source.transfer (h : Source l code q) (v : l.Valid i) (j : Fin 32) :
    Transfer l (record l j.val).base q 104 :=
  ⟨(head_in v j).trans (record_inside v j.isLt),h.valid,
    fun x hit => h.table x ⟨hit.1,((head_in v j).trans (inside_table v j.isLt)).2 x hit.2⟩⟩

theorem prepare (g : Space l i code) (src : Source l code q) (clear : Cleared l code j m n)
    (push : Reply.CallFrame l code n t)
    (out : Copied l code (record l j.val).base q 104 t u) : Prepared l code j q m u := by
  have write := out.edit push
  have slot := record_inside g.valid j.isLt
  refine ⟨clear.changed.trans (write.enlarge (head_in g.valid j)),?_,?_⟩
  · intro k hk
    have a := byte_in src.valid (k := k) hk
    have b := src.area _ a
    have c := src.free _ a
    exact (out.byte k hk).trans ((push _ b c).trans (clear.changed _ b c
      (fun e => src.table _ ⟨a,(inside_table g.valid j.isLt).2 _ e⟩)))
  · intro k lo hi
    have a := byte_in slot.1 (k := k) hi
    have b := g.data (.inl (slot.2 _ a))
    refine (write _ b.1 b.2.2 ?_).trans (clear.zero _ a)
    rw [Region.Contains,atByte slot.1 (k := k) hi]
    simp only
    omega

end Discv5.RequestStart
