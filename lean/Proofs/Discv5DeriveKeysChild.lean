import Proofs.Discv5DeriveKeysInputs
import Proofs.Discv5DeriveKeysPreserve

namespace Discv5.DeriveKeys

open Arm64 (Memory)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem status_zero (i : Input) :
    BitVec.ofNat 64 (ecdhStatus i) = 0 ↔ ecdhStatus i = 0 := by
  unfold ecdhStatus
  split
  · split <;> decide +kernel
  · decide +kernel

/-- ECDH can change its nested stack and, on success, the 33 shared point bytes.
The descriptor and the caller's spills stay live across the call. -/
structure ChildFrame (m n : Memory) (stack : Region) (depth dest : Nat) : Prop where
  valid : stack.Valid
  fits : dest + 33 ≤ stack.bytes
  ordered : depth ≤ dest
  unchanged : ∀ p, ¬ (regionSlice stack 0 depth).Contains p →
      ¬ (regionSlice stack dest 33).Contains p → n.cells p = m.cells p

theorem ChildFrame.outside {m n : Memory} {stack : Region} {d dst : Nat}
    (h : ChildFrame m n stack d dst) (p : Address) (away : ¬ stack.Contains p) :
    n.cells p = m.cells p := by
  have bound := h.fits
  have before := h.ordered
  exact h.unchanged p
    (fun hit => away (regionSlice_inside _ _ _ h.valid (by omega) _ hit))
    (fun hit => away (regionSlice_inside _ _ _ h.valid h.fits _ hit))

theorem ChildFrame.keeps {m n : Memory} {stack : Region} {d dst : Nat}
    (h : ChildFrame m n stack d dst) (base : Address) (off lo hi : Nat)
    (address : base = stack.base + BitVec.ofNat 64 off)
    (above : d ≤ off + lo) (fit : off + hi ≤ stack.bytes)
    (away : off + hi ≤ dst ∨ dst + 33 ≤ off + lo) : Retains m n base lo hi := by
  intro k left right
  have point : (regionSlice stack (off + k) 1).Contains (base + BitVec.ofNat 64 k) := by
    have inside := caller_region_contains_offset _ (regionSlice_valid stack (off + k) 1
      h.valid (by omega)) 0 (by exact Nat.zero_lt_one)
    simpa only [regionSlice, address, BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 0 = 0#64 from rfl,
      BitVec.add_zero] using inside
  apply h.unchanged
  · intro hit
    exact regionSlices_disjoint stack 0 d (off + k) 1 h.valid (by omega) (by omega) _ ⟨hit, point⟩
  · intro hit
    rcases away with earlier | later
    · exact regionSlices_disjoint stack (off + k) 1 dst 33 h.valid (by omega) h.fits _ ⟨point, hit⟩
    · exact regionSlices_disjoint stack dst 33 (off + k) 1 h.valid (by omega) (by omega) _ ⟨hit, point⟩

end Discv5.DeriveKeys
