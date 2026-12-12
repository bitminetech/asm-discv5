import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentCopySource
import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentOpenCall

namespace Discv5.MessageDecrypt.RISCV64
open Crypto.RISCV64 (Addr CPU Memory)
open Crypto.Baseline (Region)
open Crypto.Reference (ByteList)
open Crypto.AES128GCMAD.RISCV64 (Readable Writable)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Discv5.Reseed.RISCV64 (SamePermission)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem eager_readable {s cpu : CPU} {r : Region}
    (perm : SamePermission s cpu) (eager : ∀ p, cpu.mem.isLazyFree p = false)
    (before : Readable s.mem r) : Readable cpu.mem r := by
  refine ⟨before.valid, ?_⟩
  intro p hr
  have original := before.bytes p hr
  simp only [Arm64.Memory.canRead, Arm64.Memory.allNoLazyFree, Bool.and_true, Bool.and_eq_true]
    at original ⊢
  exact ⟨(allPerm_eq_of_perm perm (·.r) p 1).symm.trans original.1,
    by simp only [eager p, Bool.not_false]⟩

theorem eager_writable {s cpu : CPU} {r : Region}
    (perm : SamePermission s cpu) (eager : ∀ p, cpu.mem.isLazyFree p = false)
    (before : Writable s.mem r) : Writable cpu.mem r := by
  refine ⟨eager_readable perm eager before.toReadable, ?_⟩
  intro p hit
  exact (allPerm_eq_of_perm perm (fun p => p.w && !p.x) p 1).symm.trans (before.writes p hit)

theorem readable_slice {s : CPU} {r : Region} (before : Readable s.mem r) (o n : Nat)
    (fit : o + n ≤ r.bytes) : Readable s.mem (Crypto.HMACSHA256.regionSlice r o n) :=
  ⟨Crypto.HMACSHA256.regionSlice_valid r o n before.valid fit,
    fun p hit => before.bytes p (Crypto.HMACSHA256.regionSlice_inside r o n before.valid fit p hit)⟩

theorem writable_slice {s : CPU} {r : Region} (before : Writable s.mem r) (o n : Nat)
    (fit : o + n ≤ r.bytes) : Writable s.mem (Crypto.HMACSHA256.regionSlice r o n) :=
  ⟨readable_slice before.toReadable o n fit,
    fun p hit => before.writes p (Crypto.HMACSHA256.regionSlice_inside r o n before.valid fit p hit)⟩

theorem encoded_from_bytes {before after : Memory} {base : Addr} {value : ByteList} {extent : Nat}
    (encoded : EncodedByteList before base value) (shape : value.WellFormed) (within : value.size ≤ extent)
    (valid : (⟨base, extent⟩ : Region).Valid)
    (same : ∀ p, (⟨base, extent⟩ : Region).Contains p → after.read8 p = before.read8 p) :
    EncodedByteList after base value := by
  obtain ⟨header, _, start, payload⟩ := shape
  have word (off : Nat) (fit : off + 8 ≤ extent) :
      after.read64 (base + BitVec.ofNat 64 off) = before.read64 (base + BitVec.ofNat 64 off) := by
    apply word_from_bytes
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same _ (caller_region_contains_offset _ valid _ (by change off + j < extent; omega))
  have first := word 0 (by omega)
  simp only [BitVec.add_zero] at first
  exact ⟨first.trans encoded.size, (word 8 (by omega)).trans encoded.offset,
    (word 16 (by omega)).trans encoded.count,
    fun i => (same _ (caller_region_contains_offset _ valid _ (by have := i.isLt; change value.offset + i.val < extent; omega))).trans
      (encoded.bytes i)⟩

#print axioms encoded_from_bytes
end Discv5.MessageDecrypt.RISCV64
