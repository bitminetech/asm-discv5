import Proofs.Discv5DeriveKeysKeyData

namespace Discv5.DeriveKeys

open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)

structure Window (frame region : Region) (off size : Nat) : Prop where
  base : region = regionSlice frame off size
  validFrame : frame.Valid
  fit : off + size ≤ frame.bytes

namespace Window

variable {frame region other : Region} {off n start count : Nat}

theorem valid (w : Window frame region off n) : region.Valid :=
  w.base.symm ▸ regionSlice_valid _ _ _ w.validFrame w.fit

theorem inside (w : Window frame region off n) (p : Address) (hit : region.Contains p) :
    frame.Contains p := by
  rw [w.base] at hit
  exact regionSlice_inside _ _ _ w.validFrame w.fit p hit

theorem apart (w : Window frame region off n) (next : Window frame other start count)
    (split : off + n ≤ start ∨ start + count ≤ off) : region.Disjoint other := by
  rw [w.base, next.base]
  rcases split with forward | backward
  · exact regionSlices_disjoint _ _ _ _ _ w.validFrame forward next.fit
  · exact fun p pair => regionSlices_disjoint _ _ _ _ _ w.validFrame backward w.fit p
      ⟨pair.2, pair.1⟩

theorem disjoint (w : Window frame region off n) (avoid : frame.Disjoint other) :
    region.Disjoint other := fun p hit => avoid p ⟨w.inside p hit.1, hit.2⟩

theorem address (w : Window frame region off n) (nonempty : 0 < n) :
    region.base.toNat = frame.base.toNat + off := by
  have valid := w.validFrame
  unfold Region.Valid at valid
  have fit := w.fit
  rw [w.base, regionSlice, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]

theorem aligned (w : Window frame region off n) (nonempty : 0 < n)
    (initial : frame.base.toNat % 8 = 0) (multiple : off % 8 = 0) :
    region.base.toNat % 8 = 0 := by
  rw [w.address nonempty]
  omega

end Window

end Discv5.DeriveKeys
