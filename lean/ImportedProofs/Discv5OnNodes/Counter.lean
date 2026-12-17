import ImportedProofs.Discv5OnNodes.Indexing

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

def capped (r : Word) := if r.toNat < 5 then r else 5
def floorOne (r : Word) := if r = 0 then 1 else r

theorem capped_nat (r : Word) : (capped r).toNat = min r.toNat 5 := by
  unfold capped
  split
  · exact (Nat.min_eq_left (by omega)).symm
  · change 5 = min r.toNat 5
    exact (Nat.min_eq_right (by omega)).symm

theorem floor_nat (r : Word) : (floorOne r).toNat = max 1 r.toNat := by
  unfold floorOne
  split
  · subst r
    rfl
  · have nonzero : r.toNat ≠ 0 := by
      intro z
      have : r = 0 := BitVec.eq_of_toNat_eq z
      contradiction
    exact (Nat.max_eq_right (by omega)).symm

variable {slot : Slot} {r now : Word}

theorem limit_range (slot : Slot) (r : Word) :
    0 < limit slot r ∧ limit slot r ≤ 255 := by
  unfold limit
  split
  · omega
  · have fits := slot.total.isLt
    have nonzero : slot.total.toNat ≠ 0 := by
      intro z
      have : slot.total = 0 := BitVec.eq_of_toNat_eq z
      contradiction
    omega

theorem fresh_limit (zero : slot.total = 0) (r : Word) :
    floorOne (capped r) = num (limit slot r) := by
  apply BitVec.eq_of_toNat_eq
  rw [floor_nat,capped_nat,num_nat (by have := limit_range slot r; omega),limit,if_pos zero]

theorem widen (v : BitVec 8) : v.zeroExtend 64 = num v.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend,BitVec.toNat_setWidth,num,BitVec.toNat_ofNat]

theorem saved_limit (known : slot.total ≠ 0) (r : Word) :
    slot.total.zeroExtend 64 = num (limit slot r) := by
  rw [limit,if_neg known,widen]

theorem receipt_total (slot : Slot) (r now : Word) :
    (receipt slot r now).total.zeroExtend 64 = num (limit slot r) := by
  have bound := limit_range slot r
  rw [widen]
  change num (limit slot r % 2^8) = _
  rw [Nat.mod_eq_of_lt (by omega)]

theorem receipt_known (known : slot.total ≠ 0) (r now : Word) :
    (receipt slot r now).total = slot.total := by
  change BitVec.ofNat 8 (limit slot r) = slot.total
  rw [limit,if_neg known,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem received (slot : Slot) :
    slot.seen.zeroExtend 64 + 1 = num (slot.seen.toNat+1) := by
  rw [widen,num_inc]

theorem needs_more (slot : Slot) (r : Word) :
    (slot.seen.zeroExtend 64 + 1).toNat < (num (limit slot r)).toNat ↔
      slot.seen.toNat + 1 < limit slot r := by
  have size := slot.seen.isLt
  have := (limit_range slot r).2
  rw [received,num_nat (by omega),num_nat (by omega)]

theorem byte_seen (slot : Slot) (r now : Word) :
    (slot.seen.zeroExtend 64 + 1).truncate 8 = (receipt slot r now).seen := by
  rw [received]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.truncate,BitVec.toNat_setWidth,num_nat (by have := slot.seen.isLt; omega)]
  rfl

theorem overflow_finishes (full : slot.seen = 255) (r now : Word) :
    (receipt slot r now).seen = 0 ∧ (receipt slot r now).extend = none := by
  have bound := (limit_range slot r).2
  have hi : slot.seen.toNat = 255 := by rw [full]; rfl
  simp only [receipt,hi,if_neg (show ¬ (255:Nat)+1 < limit slot r by omega)]
  exact ⟨rfl,True.intro⟩

end Discv5.OnNodes
