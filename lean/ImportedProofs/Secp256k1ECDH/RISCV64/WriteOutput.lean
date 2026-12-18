import ImportedProofs.Secp256k1ECDH.RISCV64.PublishArea

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Secp256k1PublicKey.ARM64 (compressedAt)

theorem ReadyToPublish.write {s u t : CPU} {i} (ready : ReadyToPublish s u t i)
    (h : Entry s) :
    Published t (published t) ∧
      compressedAt (published t).mem (s.reg 12) = publicationBytes t := by
  have valid := h.slotValid ready.coordinatesAt (by decide)
  have first : regionSlice (coordinates t) 0 32 =
      (⟨t.reg 2 + 224#64, 32⟩ : Crypto.Baseline.Region) := by
    simp [regionSlice, coordinates]
  have inside := regionSlice_inside _ 0 32 valid (by change 32 ≤ 64; decide)
  have extent := regionSlice_valid _ 0 32 valid (by change 32 ≤ 64; decide)
  rw [first] at inside extent
  refine ⟨publish_effect t, ?_⟩
  rw [← ready.dest]
  exact published_bytes t extent fun hit => ready.separated h _ ⟨inside _ hit, ready.tag h⟩

end Discv5.Imported.Secp256k1ECDH.RISCV64
