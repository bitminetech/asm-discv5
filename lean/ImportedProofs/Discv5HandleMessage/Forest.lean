import ImportedProofs.Discv5ENRDecode.CanonicalHead
import ImportedProofs.Discv5HandleMessage.Records
import RlpProofs.DecodedForest

namespace Discv5.HandleMessage
open Rlp.Reference EthLib.Serialization.Rlp
open ENRDecode (wireIntervals_append joinEncodings_append joinEncodings_cons_bytes)

set_option maxRecDepth 24000
set_option maxHeartbeats 1200000

/-- A completed run of siblings. The two record indices and the two
    wire offsets are half-open intervals. Accumulated items are reversed,
    as in the supplier's DecodedForest. -/
inductive Forest (wire : ByteArray) (rs : Array Record) :
    Nat → Nat → Nat → Nat → List Item → Prop where
  | empty (i pos : Nat) (fit : pos ≤ wire.size) : Forest wire rs i i pos pos []
  | bytes {first i start pos off len items}
      (prior : Forest wire rs first i start pos items)
      (record : rs[i]? = some ⟨.bytes,off,len,1⟩)
      (progress : pos ≤ off + len) (within : off + len ≤ wire.size)
      (encoded : encode (.bytes (wire.extract off (off+len))) = .ok (wire.extract pos (off+len))) :
      Forest wire rs first (i+1) start (off+len) (.bytes (wire.extract off (off+len)) :: items)
  | list {first i stop start pos off len items contents}
      (prior : Forest wire rs first i start pos items)
      (record : rs[i]? = some ⟨.list,off,len,stop-i⟩)
      (progress : pos ≤ off) (within : off + len ≤ wire.size)
      (header : lengthPrefix .list len = .ok (wire.extract pos off))
      (body : Forest wire rs (i+1) stop off (off+len) contents) :
      Forest wire rs first stop start (off+len) (.list contents.reverse :: items)

variable {wire : ByteArray} {rs : Array Record} {first stop start pos : Nat} {items : List Item}

theorem Forest.decoded (f : Forest wire rs first stop start pos items) :
    DecodedForest wire rs first stop items := by
  induction f with
  | empty => exact .empty _
  | bytes _ record _ fit _ ih => exact .bytes ih record fit
  | list _ record _ fit _ _ ih tail => exact .list ih record fit tail

theorem Forest.ordered (f : Forest wire rs first stop start pos items) : start ≤ pos := by
  induction f <;> omega

theorem Forest.transport {table : Array Record} (f : Forest wire rs first stop start pos items)
    (same : ∀ j, first ≤ j → j < stop → table[j]? = rs[j]?) :
    Forest wire table first stop start pos items := by
  induction f with
  | empty _ _ fit => exact .empty _ _ fit
  | bytes prior record progress fit code ih =>
    have := prior.decoded.ordered
    exact .bytes (ih fun j lo hi => same j lo (by omega))
      ((same _ (by omega) (by omega)).trans record) progress fit code
  | list prior record progress fit header body ih tail =>
    have := prior.decoded.ordered
    have := body.decoded.ordered
    exact .list (ih fun j lo hi => same j lo (by omega)) ((same _ (by omega) (by omega)).trans record)
      progress fit header (tail fun j lo hi => same j (by omega) hi)

theorem joined_cons {mid : Nat} {x : Item} (ordered : start ≤ mid) (progress : mid ≤ pos)
    (bound : pos ≤ wire.size) (prior : joinEncodings items.reverse = .ok (wire.extract start mid))
    (next : encode x = .ok (wire.extract mid pos)) :
    joinEncodings (x::items).reverse = .ok (wire.extract start pos) := by
  have single : joinEncodings [x] = .ok (wire.extract mid pos) := by
    have empty : joinEncodings [] = .ok ByteArray.empty := rfl
    simpa only [ByteArray.append_empty] using joinEncodings_cons_bytes next empty
  rw [List.reverse_cons,joinEncodings_append prior single,wireIntervals_append ordered progress bound]

theorem Forest.joined (f : Forest wire rs first stop start pos items) :
    joinEncodings items.reverse = .ok (wire.extract start pos) := by
  induction f with
  | empty _ pos fit =>
    have eq : wire.extract pos pos = ByteArray.empty := by
      apply ByteArray.ext
      apply Array.ext
      · change (wire.extract pos pos).size = 0
        rw [ByteArray.size_extract,Nat.min_eq_left fit,Nat.sub_self]
      · intro i hi _
        change i < (wire.extract pos pos).size at hi
        rw [ByteArray.size_extract,Nat.min_eq_left fit,Nat.sub_self] at hi
        omega
    rw [eq]; rfl
  | bytes prior _ progress fit encoded ih => exact joined_cons prior.ordered progress fit ih encoded
  | @list _ _ _ _ cursor off len _ _ prior _ progress fit header body ih tail =>
    refine joined_cons prior.ordered (by omega) fit ih ?_
    simp only [encode,bind,Except.bind,tail]
    rw [ByteArray.size_extract,Nat.min_eq_left fit,Nat.add_sub_cancel_left,header]
    exact congrArg Except.ok (wireIntervals_append progress (by omega) fit)

/-- The decoder's list payload fields, ignored by generic RLP tree
    interpretation, locate the original canonical bytes for NODES. -/
def Geometry (wire : ByteArray) (rs : Array Record) (j : Nat) : Prop :=
  let r := recordAt rs j
  r.kind = .list →
    ∃ begin, begin ≤ r.offset ∧ r.offset+r.length ≤ wire.size ∧
      lengthPrefix .list r.length = .ok (wire.extract begin r.offset) ∧
      joinEncodings (children rs wire j) = .ok (wire.extract r.offset (r.offset+r.length))

theorem Forest.geometry (f : Forest wire rs first stop start pos items) :
    ∀ j, first ≤ j → j < stop → Geometry wire rs j := by
  induction f with
  | empty => intro j lo hi; omega
  | @bytes _ i _ _ _ _ _ _ record _ _ _ ih =>
    intro j lo hi
    by_cases lt : j < i
    · exact ih j lo lt
    · have eq : j = i := by omega
      subst j
      simp [Geometry,recordAt,record]
  | @list _ i stop _ cursor off len _ _ _ record progress fit header body ih tail =>
    intro j lo hi
    by_cases lt : j < i
    · exact ih j lo lt
    by_cases gt : i+1 ≤ j
    · exact tail j gt hi
    have eq : j = i := by omega
    subst j
    have row : recordAt rs i = ⟨.list,off,len,stop-i⟩ := by simp [recordAt,record]
    simp only [Geometry,row]
    intro _
    refine ⟨cursor,progress,fit,header,?_⟩
    rw [children,childrenOf,row,show i+(stop-i) = stop by omega,body.decoded.values]
    exact body.joined

end Discv5.HandleMessage
