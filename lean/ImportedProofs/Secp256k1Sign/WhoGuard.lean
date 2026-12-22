import ImportedProofs.Secp256k1Sign.WhoRetain

namespace Discv5.OnWhoareyou
open Crypto.Baseline (Address Region)
open Discv5.SendMessage (offset_within)
open Discv5.SendMessage.Layout (cursor_inside)
set_option maxHeartbeats 1300000

variable {i : Input} {q : Address}

theorem below_saved (top : Address) (n b : Nat) (room : n + b < 2^64) :
    ¬(Region.mk (top - BitVec.ofNat 64 n) n).Contains (top + BitVec.ofNat 64 b) := by
  simp only [Region.Contains,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
  omega

theorem outside_held (v : i.layout.Valid i.send) (free : ¬held i q) :
    ¬i.layout.cursor.Contains q ∧ ¬(pointArea i).Contains q ∧
      ∀ d : Sample, ¬(d.region i).Contains q := by
  have room := v.room
  have point := offset_within (off := 13128) (n := 33) v.scratch.1 (by omega) (by decide)
  refine ⟨fun hit => free (.inl ((cursor_inside v).2 _ hit)),
    fun hit => free (.inr (point.2 _ hit)),?_⟩
  intro d hit
  have inside := offset_within (off := d.offset) (n := d.size) v.scratch.1
    (by cases d <;> simp only [Sample.offset,Sample.size] <;> omega) (by cases d <;> decide)
  exact free (.inr (inside.2 _ hit))

end Discv5.OnWhoareyou
