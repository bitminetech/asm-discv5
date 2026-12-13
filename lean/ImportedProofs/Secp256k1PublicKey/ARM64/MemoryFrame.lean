import ImportedProofs.Secp256k1PublicKey.ARM64.PrepareValues

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (Memory State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (codeLoaded_iff caller_region_contains_offset)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells frameMem)
open Crypto.HMACSHA256 (stackRegion_valid regionSlice regionSlice_valid regionSlice_inside)
open Secp256k1PointAdd.ARM64 (read_limbs_eq)

def KeepsRegion (m n : Memory) (r : Region) : Prop := ∀ p, r.Contains p → m.cells p = n.cells p

theorem KeepsRegion.trans {m n o : Memory} {r : Region}
    (mn : KeepsRegion m n r) (no : KeepsRegion n o r) : KeepsRegion m o r :=
  fun p inside => (mn p inside).trans (no p inside)

theorem KeepsRegion.slice {m n : Memory} {r : Region} (kept : KeepsRegion m n r)
    (valid : r.Valid) (off size : Nat) (fit : off + size ≤ r.bytes) :
    KeepsRegion m n (regionSlice r off size) :=
  fun p inside => kept p (regionSlice_inside r off size valid fit p inside)

theorem KeepsRegion.loaded {m n : Memory} {p : Arm64.Program}
    (kept : KeepsRegion m n (text p)) (loaded : p.CodeLoaded n) : p.CodeLoaded m := by
  have h := codeLoaded_iff.mp loaded
  apply codeLoaded_iff.mpr
  refine ⟨h.1, h.2.1, ?_⟩
  intro i within
  have cell := kept _ (caller_region_contains_offset (text p) h.2.1 i within)
  change m.cells (p.base + BitVec.ofNat 64 i) = n.cells (p.base + BitVec.ofNat 64 i) at cell
  simpa only [Memory.read8, Memory.perm, Memory.isLazyFree, cell] using h.2.2 i within

theorem KeepsRegion.word {m n : Memory} {r : Region}
    (kept : KeepsRegion m n r) (valid : r.Valid) (i : Nat) (fits : i + 8 ≤ r.bytes) :
    m.read64 (r.base + BitVec.ofNat 64 i) = n.read64 (r.base + BitVec.ofNat 64 i) := by
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact kept _ (caller_region_contains_offset r valid _ (by have := j.isLt; omega))

theorem KeepsRegion.limbs {m n : Memory} {r : Region}
    (kept : KeepsRegion m n r) (valid : r.Valid) (i : Nat) (fits : i + 32 ≤ r.bytes) :
    readLimbs m (r.base + BitVec.ofNat 64 i) = readLimbs n (r.base + BitVec.ofNat 64 i) :=
  read_limbs_eq r valid i fits kept

theorem prepare_keeps_region {base : Addr} {s decision : State} (entry : EntryMemory base s)
    (d : Dispatched base s decision) (effects : PrepareEffects decision) (r : Region)
    (outsideLocal : (localFrame s).Disjoint r) (outsideSaves : (spills s).Disjoint r) :
    KeepsRegion (Crypto.ARM64.Imported.runDecoded prepareMul decision).mem s.mem r := by
  have localEq : (⟨decision.sp, 384⟩ : Region) = localFrame s := by rw [d.stack]; rfl
  have localValid : (⟨decision.sp, 384⟩ : Region).Valid := localEq.symm ▸ stackRegion_valid _ _ entry.available
  have spillValid : (spills s).Valid := stackRegion_valid _ _ (by have := entry.available; omega)
  intro p inside
  have alone : ¬ (⟨decision.sp, 384⟩ : Region).Contains p := by
    rw [localEq]
    exact fun hit => outsideLocal p ⟨hit, inside⟩
  rw [effects.frame localValid p alone, d.memory]
  exact spill_cells spillValid (fun hit => outsideSaves p ⟨hit, inside⟩)

end Discv5.Imported.Secp256k1PublicKey.ARM64
