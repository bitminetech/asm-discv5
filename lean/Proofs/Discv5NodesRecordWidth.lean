import Proofs.Discv5NodesRecordPrefix
import Proofs.Discv5NodesRecordWorkspace

namespace Discv5.NodesRecord

open Discv5.Baseline Discv5.LogDistance
open Discv5.OnAddNode (Inside window window_inside window_base)
open EthLib.Serialization.Rlp (Item)

theorem rounded_width (n : Address) (long : 55 < n.toNat) :
    (BitVec.ofNat 64 (bitLength n + 7) >>> 3) + 1#64 = BitVec.ofNat 64 (prefixWidth n) := by
  have bound : bitLength n ≤ 64 := bitLength_bound n 64
  have shift : BitVec.ofNat 64 (bitLength n + 7) >>> 3 = BitVec.ofNat 64 (RLPHeader.lengthBytes n) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : bitLength n + 7 < 2^64),
      Nat.mod_eq_of_lt (by have := RLPHeader.lengthBytes_bound n; omega : RLPHeader.lengthBytes n < 2^64),
      Nat.shiftRight_eq_div_pow]
    rfl
  rw [shift, prefixWidth, if_neg (by omega), BitVec.ofNat_add]

variable {l : Layout} {items : List Item} {n : Address}

/-- `payload` is the offset from the start of the RLP message stored in
the item. The first byte of the item can be the first byte of the message. -/
structure Located (l : Layout) {items : List Item} {n : Address}
    (view : ListView items n) (payload : Nat) : Prop where
  headerRoom : view.header.size ≤ payload
  range : payload + n.toNat ≤ l.messageSize

variable {view : ListView items n} {payload : Nat}

def source (l : Layout) (payload : Nat) (n : Address) :=
  window l.message.base (payload - prefixWidth n) (n.toNat + prefixWidth n)

theorem Located.bounds (atItem : Located l view payload) (valid : l.Valid) :
    prefixWidth n ≤ payload ∧ payload ≤ 1280 ∧ n.toNat + prefixWidth n ≤ 1280 := by
  have pre := atItem.headerRoom
  rw [prefix_exact n view.headerEq] at pre
  have := atItem.range
  have := valid.messageRoom
  omega

theorem Located.address (atItem : Located l view payload) (valid : l.Valid) :
    l.message.base + BitVec.ofNat 64 payload - BitVec.ofNat 64 (prefixWidth n) =
      (source l payload n).base := by
  obtain ⟨le,fit,_⟩ := atItem.bounds valid
  unfold source window
  rw [← BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) le]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem Located.grant (atItem : Located l view payload) (valid : l.Valid) :
    Inside (source l payload n) l.message := by
  have := (width_bounds n).1
  have := (atItem.bounds valid).1
  have := atItem.range
  exact window_inside (Layout.message_inside valid).1 (by change _ < l.messageSize; omega)
    (by change _ ≤ l.messageSize; omega)

theorem Located.count (atItem : Located l view payload) (valid : l.Valid) :
    (n + BitVec.ofNat 64 (prefixWidth n)).toNat = (source l payload n).size ∧
    (source l payload n).size = (view.header ++ view.payload).size := by
  have := (atItem.bounds valid).2.2
  have count := view.count (by rw [view.size]; omega)
  rw [view.size] at count ⊢
  exact ⟨count,rfl⟩

end Discv5.NodesRecord
