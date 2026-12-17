import ImportedProofs.Discv5OnNodes.Keep

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

open Arm64 (Memory)
variable {l : Layout} {i : Input} {d : SendMessage.Input} {m : Memory}
  {a : Query} {x : Item} {xs : List Item} {j k : Nat}

abbrev num (n : Nat) : Word := BitVec.ofNat 64 n

theorem num_nat (fit : j ≤ 1280) : (num j).toNat = j :=
  Nat.mod_eq_of_lt (by omega)

theorem num_add (j k : Nat) : num j + num k = num (j+k) :=
  (BitVec.ofNat_add _ _).symm

theorem num_inc (j : Nat) : num j + 1 = num (j+1) := num_add j 1

theorem end_index (ok : entries a = some xs) :
    num (first a 2) + num (1+childrenRecords xs) = num (stop a) := by
  rw [num_add,stop_eq ok,start,Nat.add_assoc]

theorem location_eq (l : Layout) (a : Query) (j : Nat) :
    location l a j = origin l a + (BitVec.ofNat 64 j <<< 5) := by
  rw [location,recordAddress,Reference.MsgField.recordSize,Nat.mul_comm,BitVec.ofNat_mul,
    BitVec.shiftLeft_eq_mul_twoPow]
  rfl

theorem record_index (l : Layout) (a : Query) (j : Nat) (fit : j ≤ 1280) :
    (location l a j - origin l a) >>> 5 = BitVec.ofNat 64 j := by
  rw [location,recordAddress,BitVec.add_comm,BitVec.add_sub_cancel]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow]
  change (32*j % 2^64) / 32 = j % 2^64
  omega

theorem field_index (l : Layout) (valid : (shape a).Valid) (hit : entries a = some xs) :
    (field l a 2 - origin l a) >>> 5 = num (first a 2) := by
  rw [root_eq hit]
  have hi : (shape a).records ≤ 1280 := valid.1
  have lt := OnPong.first_bounds (r := 2) (entries_iff.mp hit)
  exact record_index l a _ (by omega)

theorem aligned_location (h : Decoded m l a) (v : l.Valid d)
    (fit : j < (shape a).records) : (location l a j).toNat % 8 = 0 := by
  rw [h.location_nat v fit,h.origin_nat v]
  have align := v.scratch.2
  have := h.aligned
  omega

theorem Child.width (child : Child i.query j x) (h : Supplied l i d m) :
    counts l i.query m j = num (subtreeRecords x) := by
  have go (before after : List Item) (p : Nat)
      (tail : EncodedTail (counts l i.query m) p ((before ++ x :: after).map subtreeRecords)) :
      counts l i.query m (p + childrenRecords before) = num (subtreeRecords x) := by
    induction before generalizing p with
    | nil =>
      simp only [List.nil_append,List.map_cons,EncodedTail] at tail
      simpa only [childrenRecords,Nat.add_zero] using tail.1
    | cons y ys ih =>
      simp only [List.cons_append,List.map_cons,EncodedTail] at tail
      rw [childrenRecords,← Nat.add_assoc]
      exact ih _ tail.2
  obtain ⟨before,after,hit,rfl⟩ := child
  exact go before after _ (h.widths _ hit)

theorem index_fits (valid : (shape a).Valid) (ok : entries a = some xs) (pos : j ≤ stop a) :
    (num j).toNat = j :=
  num_nat (Nat.le_trans pos (Nat.le_trans (stop_bound ok) valid.1))

theorem inspect_lt (valid : (shape a).Valid) (ok : entries a = some xs) (pos : j ≤ stop a) :
    (num j).toNat < (num (stop a)).toNat ↔ j < stop a := by
  rw [index_fits valid ok pos,index_fits valid ok le_rfl]

end Discv5.OnNodes
