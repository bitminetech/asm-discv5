import Proofs.Discv5DeriveKeysData

namespace Discv5.DeriveKeys

open Arm64 (Memory)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

theorem Retains.word {m n : Memory} {p : Address} {lo hi : Nat}
    (h : Retains m n p lo hi) (off : Nat) (left : lo ≤ off) (right : off + 8 ≤ hi) :
    n.read64 (p + BitVec.ofNat 64 off) = m.read64 (p + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega) (by omega)

theorem Retains.ofOutside {m n : Memory} {p : Address} {lo hi : Nat}
    (fit : hi ≤ 4096) (same : ∀ a, lo ≤ (a - p).toNat → (a - p).toNat < hi →
      n.cells a = m.cells a) : Retains m n p lo hi := by
  intro k above below
  have d : (p + BitVec.ofNat 64 k - p).toNat = k := by
    rw [show p + BitVec.ofNat 64 k - p = BitVec.ofNat 64 k by bv_omega,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact same _ (by rwa [d]) (by rwa [d])

theorem header_preserves {m : Memory} {p : Address} {size count : Address}
    (lo hi : Nat) (lower : 24 ≤ lo) (upper : hi ≤ 4096) :
    Retains m (putHeader m p size count) p lo hi :=
  Retains.ofOutside upper fun _ start _ => putHeader_outside _ _ _ _ _ (Nat.le_trans lower start)

end Discv5.DeriveKeys
