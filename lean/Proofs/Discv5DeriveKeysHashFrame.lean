import Proofs.Discv5DeriveKeysWindow

namespace Discv5.DeriveKeys

open Arm64 (Memory)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem Window.hit {frame : Region} {addr : Address} {off n : Nat}
    (w : Window frame ⟨addr, n⟩ off n) (j : Nat) (bound : j < n) :
    Region.Contains ⟨addr, n⟩ (addr + BitVec.ofNat 64 j) :=
  caller_region_contains_offset _ w.valid j bound

theorem Window.retain {frame : Region} {addr : Address} {off lo hi : Nat} {m n : Memory}
    (w : Window frame ⟨addr + BitVec.ofNat 64 lo, hi - lo⟩ off (hi - lo))
    (same : ∀ p, Region.Contains ⟨addr + BitVec.ofNat 64 lo, hi - lo⟩ p →
      n.cells p = m.cells p) :
    Retains m n addr lo hi := by
  intro j left right
  apply same
  have hit := w.hit (j - lo) (by omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le left] at hit
  exact hit

end Discv5.DeriveKeys
