import ImportedProofs.Secp256k1Verify.ARM64.SignatureLoad

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.AES128GCMAE.ARM64 (Readable)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.P256.PointLoad (read_be_limbs_on)
open Secp256k1LiftX.ARM64 (wrapperScope)

theorem Entry.afterLiftCells {s t : State} (h : Entry s)
    (liftCells : ∀ p, ¬ (wrapperScope (liftState s)).exclusive p →
      t.mem.cells p = (frameMem s 96#64).cells p)
    (p : Word) (outside : ¬ (stack s).Contains p) : t.mem.cells p = s.mem.cells p :=
  (liftCells p (h.liftAvoidsOutsideStack p outside)).trans
    ((congrArg (fun m : Arm64.Memory => m.cells p) h.liftRegisters.memory).symm.trans
      (h.liftMemoryOutsideStack p outside))

theorem four_words {s : State} {region : Region} (grant : Readable s.mem region) (offset : Nat)
    (fits : offset + 32 ≤ region.bytes) : FourWords s (region.base + BitVec.ofNat 64 offset) := by
  have permission (j : Nat) (hj : offset + j + 8 ≤ region.bytes) :
      s.mem.canRead (region.base + BitVec.ofNat 64 offset + BitVec.ofNat 64 j) 8 = true := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_read _ _ grant.valid grant.bytes _ _ hj
  refine ⟨?_, permission 8 (by omega), permission 16 (by omega), permission 24 (by omega)⟩
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using permission 0 (by omega)

theorem readable_on {s t : State} {region : Region} (grant : Readable s.mem region)
    (same : ∀ p, region.Contains p → t.mem.cells p = s.mem.cells p) : Readable t.mem region := by
  refine ⟨grant.valid, ?_⟩
  intro p hp
  rw [canRead_cells_eq _ _ _ _ (fun j hj => ?_)]
  · exact grant.bytes p hp
  · have zero : j = 0 := by omega
    simpa [zero] using same p hp

end Discv5.Imported.Secp256k1Verify.ARM64
