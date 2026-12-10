import Proofs.Discv5SessionPutReference
namespace Discv5.SessionPut
open Discv5.SessionFind

theorem byte_equal_congr (a b c d : Nat → BitVec 8) (n : Nat)
    (ha : ∀ i < n, a i = c i) (hb : ∀ i < n, b i = d i) :
    Discv5.Reference.byteEqual a b n = Discv5.Reference.byteEqual c d n := by
  unfold Discv5.Reference.byteEqual
  have eq : (List.range n).all (fun i => a i == b i) = (List.range n).all (fun i => c i == d i) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,List.mem_range,beq_iff_eq]
    constructor <;> intro h i hi
    · rw [←ha i hi, ←hb i hi]; exact h i hi
    · rw [ha i hi, hb i hi]; exact h i hi
  rw [eq]

theorem qualifies_congr (needle endpoint needle0 endpoint0 : Nat → BitVec 8) (a b : Slot)
    (hmark : a.marker = b.marker)
    (haid : ∀ i < 32, a.identifier i = b.identifier i)
    (haep : ∀ i < 32, a.endpoint i = b.endpoint i)
    (hneed : ∀ i < 32, needle i = needle0 i)
    (hept : ∀ i < 32, endpoint i = endpoint0 i) :
    qualifies needle endpoint a = qualifies needle0 endpoint0 b := by
  unfold qualifies
  simp only [identifierSize, endpointSize]
  rw [hmark, byte_equal_congr _ _ _ _ _ haid hneed, byte_equal_congr _ _ _ _ _ haep hept]

theorem search_congr_bounded (a b : Nat → Slot) (id ep id0 ep0 : Nat → BitVec 8)
    (ha : ∀ k < 256, (a k).marker = (b k).marker ∧
      (∀ i < 32, (a k).identifier i = (b k).identifier i) ∧
      (∀ i < 32, (a k).endpoint i = (b k).endpoint i))
    (hid : ∀ i < 32, id i = id0 i) (hep : ∀ i < 32, ep i = ep0 i)
    (n start : Nat) (bounds : start + n ≤ 256) : search a id ep start n = search b id0 ep0 start n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    have hk : start < 256 := by omega
    obtain ⟨hm,hi,he⟩ := ha start hk
    have q := qualifies_congr id ep id0 ep0 (a start) (b start) hm hi he hid hep
    simp only [search, q]
    split
    · rfl
    · exact ih (start+1) (by omega)

theorem oldest_congr_bounded (a b : Nat → Slot)
    (ha : ∀ k < 256, (a k).marker = (b k).marker)
    (n start oldest : Nat) (bounds : start + n ≤ 256) (oldbound : oldest < 256) :
    chooseFreeOrOldest a n start oldest = chooseFreeOrOldest b n start oldest := by
  induction n generalizing start oldest with
  | zero => rfl
  | succ n ih =>
    have hk : start < 256 := by omega
    simp only [chooseFreeOrOldest, ha start hk, ha oldest oldbound]
    split
    · rfl
    · apply ih
      · omega
      · split <;> omega

theorem selected_congr_bounded (a b : Nat → Slot) (id ep id0 ep0 : Nat → BitVec 8)
    (ha : ∀ k < 256, (a k).marker = (b k).marker ∧
      (∀ i < 32, (a k).identifier i = (b k).identifier i) ∧
      (∀ i < 32, (a k).endpoint i = (b k).endpoint i))
    (hid : ∀ i < 32, id i = id0 i) (hep : ∀ i < 32, ep i = ep0 i) :
    selected a id ep = selected b id0 ep0 := by
  unfold selected reference
  simp only [slotCount]
  rw [search_congr_bounded a b id ep id0 ep0 ha hid hep 256 0 (by omega)]
  split
  · rfl
  · exact oldest_congr_bounded a b (fun k hk => (ha k hk).1) 256 0 0 (by omega) (by omega)
end Discv5.SessionPut
