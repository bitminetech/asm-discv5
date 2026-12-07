import Proofs.Discv5RequestMessageRISCV64Fetch

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

theorem regionSpan {r : Region} (valid : r.Valid) {offset width : Nat} (inside : offset + width ≤ r.size) :
    Span r (r.base + BitVec.ofNat 64 offset) width := by
  intro i fit
  have bound : r.base.toNat + r.size ≤ 2^64 := valid
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  change r.base.toNat ≤ _ ∧ _ < r.base.toNat + r.size
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem temporary_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (temporary s).Valid := by
  have fit := entry.scratchBound
  have total : (scratch s).toNat + 11016 < 2^64 := by change (scratch s).toNat + 11016 + 37 < 2^64 at fit; omega
  change (scratch s + 11016#64).toNat + 37 ≤ 2^64
  rw [BitVec.toNat_add, show (11016#64).toNat = 11016 from rfl, Nat.mod_eq_of_lt total]
  change (scratch s).toNat + 11016 + 37 < 2^64 at fit
  omega

theorem scratch_slot {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    Span (stateLoan s) (scratch s + 8#64) 8 := by
  have valid := entry.inputValid (stateLoan s) (by simp [inputs])
  have span := regionSpan valid (offset := 0) (width := 8) (Nat.le_refl 8)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using span

theorem sequence_slot {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    Span (sequenceLoan p s) (context p s + 104#64) 8 := by
  have valid := entry.inputValid (sequenceLoan p s) (by simp [inputs])
  have span := regionSpan valid (offset := 0) (width := 8) (Nat.le_refl 8)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using span

theorem request_span {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {offset width : Nat} (fits : offset + width ≤ 146) :
    Span (requestLoan s) (request s + BitVec.ofNat 64 offset) width :=
  regionSpan (entry.inputValid (requestLoan s) (by simp [inputs])) fits

theorem aligned_add {a : Address} {n width : Nat} (aAligned : a.toNat % width = 0)
    (nAligned : n % width = 0) (widthPower : width ∣ 2^64) :
    (a + BitVec.ofNat 64 n).toNat % width = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ widthPower, Nat.add_mod,
    Nat.mod_mod_of_dvd _ widthPower, aAligned, nAligned, Nat.zero_add, Nat.zero_mod]

theorem contains_index {r : Region} {address : Address} (inside : r.Contains address) :
    ∃ i < r.size, address = r.base + BitVec.ofNat 64 i := by
  rcases inside with ⟨lo, hi⟩
  refine ⟨address.toNat - r.base.toNat, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  have off : address.toNat - r.base.toNat < 2^64 := by have := address.isLt; omega
  have sum : r.base.toNat + (address.toNat - r.base.toNat) = address.toNat := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt off, sum, Nat.mod_eq_of_lt address.isLt]

end Discv5.RequestMessage.RISCV64
