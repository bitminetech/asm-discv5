import ImportedProofs.Secp256k1PointAffine.RISCV64.EntryMemory

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.P256.ModPow.RISCV64 (Readable Writable run_allowed_after)
open Crypto.X25519.Invert.RISCV64 (Op execute)

theorem slice_aligned {r : Region} (aligned : r.base.toNat % 8 = 0) (off size : Nat)
    (multiple : off % 8 = 0) : (regionSlice r off size).base.toNat % 8 = 0 := by
  change (r.base + BitVec.ofNat 64 off).toNat % 8 = 0
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem Readable.slice {s : CPU} {r : Region} (data : Readable s.mem r) (off size : Nat)
    (multiple : off % 8 = 0) (fits : off + size ≤ r.bytes) : Readable s.mem (regionSlice r off size) :=
  ⟨regionSlice_valid r off size data.extent fits, slice_aligned data.aligned off size multiple,
    fun p hit => data.bytes p (regionSlice_inside r off size data.extent fits p hit)⟩

theorem Writable.slice {s : CPU} {r : Region} (data : Writable s.mem r) (off size : Nat)
    (multiple : off % 8 = 0) (fits : off + size ≤ r.bytes) : Writable s.mem (regionSlice r off size) :=
  ⟨regionSlice_valid r off size data.extent fits, slice_aligned data.aligned off size multiple,
    fun p hit => data.bytes p (regionSlice_inside r off size data.extent fits p hit)⟩

theorem Readable.after {r : Region} {s : CPU} (data : Readable s.mem r) (ops : List Op) :
    Readable (execute ops s).mem r := by
  refine ⟨data.extent, data.aligned, ?_⟩
  intro p hit
  have allowed : (Access.read p .byte).permitted s.mem = true := by
    simpa [Access.permitted, Width.bytes, Nat.mod_one] using data.bytes p hit
  simpa [Access.permitted, Width.bytes, Nat.mod_one] using run_allowed_after ops s _ allowed

theorem Writable.after {r : Region} {s : CPU} (data : Writable s.mem r) (ops : List Op) :
    Writable (execute ops s).mem r := by
  refine ⟨data.extent, data.aligned, ?_⟩
  intro p hit
  have allowed : (Access.write p .byte).permitted s.mem = true := by
    simpa [Access.permitted, Width.bytes, Nat.mod_one] using data.bytes p hit
  simpa [Access.permitted, Width.bytes, Nat.mod_one] using run_allowed_after ops s _ allowed

theorem Readable.afterPowerEntry {r : Region} {s : CPU} (data : Readable s.mem r) :
    Readable (powerEntry s).mem r := by
  rw [← power_entry_run]
  exact Readable.after data _

theorem Writable.afterPowerEntry {r : Region} {s : CPU} (data : Writable s.mem r) :
    Writable (powerEntry s).mem r := by
  rw [← power_entry_run]
  exact Writable.after data _

end Discv5.Imported.Secp256k1PointAffine.RISCV64
