import Proofs.Discv5DeriveKeysTransfer

namespace Discv5.DeriveKeys

open Arm64 (Memory)
open AES128GHASH.RV64 (octets)

theorem Piece.below {piece : Piece} {p a : Address} (hit : (piece.dst p).Contains a) :
    (a - p).toNat < 752 := by
  have count := Piece.delta hit
  have fits := piece.fits
  change (a - (p + BitVec.ofNat 64 piece.offset)).toNat < piece.size at count
  have shift : a - p = a - (p + BitVec.ofNat 64 piece.offset) + BitVec.ofNat 64 piece.offset := by
    bv_omega
  rw [shift, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show piece.offset < 2^64 by omega)]
  omega

theorem Piece.Transferred.rest {m n : Memory} {p : Address} {i : Input} {piece : Piece}
    (h : piece.Transferred m n p i) (a : Address) (outside : 752 ≤ (a - p).toNat) :
    n.cells a = m.cells a :=
  h.outside a (fun hit => Nat.not_lt.mpr outside (Piece.below hit))

theorem Piece.Transferred.ofBytes {m n : Memory} {p : Address} {i : Input} {piece : Piece}
    (src : Address) (expected : octets m src piece.size = piece.bytes i)
    (copied : ∀ j < piece.size, n.read8 (p + BitVec.ofNat 64 piece.offset + BitVec.ofNat 64 j) =
      m.read8 (src + BitVec.ofNat 64 j))
    (unchanged : ∀ a, ¬ (piece.dst p).Contains a → n.cells a = m.cells a) :
    piece.Transferred m n p i := by
  refine ⟨Eq.trans ?_ expected, unchanged⟩
  apply List.ext_getElem
  · simp [octets]
  · intro j hj _
    have fit : j < piece.size := by simpa [octets] using hj
    simp [octets, copied j fit]

end Discv5.DeriveKeys
