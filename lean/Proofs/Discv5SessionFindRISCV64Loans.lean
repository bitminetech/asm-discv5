import Proofs.Discv5SessionFindRISCV64Fetch
import Proofs.Discv5ByteEqualRISCV64Fetch

namespace Discv5.SessionFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)

theorem context_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (contextLoan s).Valid := by
  have fit := entry.contextValid
  change (scratch s + 8#64).toNat + 8 ≤ 2^64
  have sum : (scratch s + 8#64).toNat = (scratch s).toNat + 8 := by
    rw [BitVec.toNat_add, show (8#64).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

theorem context_span {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    Span (contextLoan s) (context s) 8 :=
  fun i hi => region_contains_offset (contextLoan s) (context_valid entry) i hi

theorem table_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (tableLoan p s).Valid := by
  have fit := entry.tableValid
  change (statePointer p s + BitVec.ofNat 64 sessionsOffset).toNat + slotCount * slotSize ≤ 2^64
  have h : (statePointer p s + BitVec.ofNat 64 sessionsOffset).toNat =
      (statePointer p s).toNat + sessionsOffset := by
    rw [BitVec.toNat_add, show (BitVec.ofNat 64 sessionsOffset).toNat = sessionsOffset from rfl,
      Nat.mod_eq_of_lt (by unfold slotCount slotSize sessionsOffset at *; omega)]
  rw [h]
  exact fit

theorem table_span {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {index off width : Nat} (listed : index < slotCount) (fit : off + width ≤ slotSize) :
    Span (tableLoan p s) (slotAddress (table p s) index + BitVec.ofNat 64 off) width := by
  intro i hi
  unfold slotAddress
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply region_contains_offset _ (table_valid entry)
  change index * slotSize + (off + i) < slotCount * slotSize
  unfold slotCount slotSize at *
  omega

theorem field_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {index : Nat} (listed : index < slotCount) (ep : Bool) :
    (Region.mk (slotAddress (table p s) index + fieldOffset ep) 32).Valid := by
  have fit := table_valid entry
  change (table p s).toNat + slotCount * slotSize ≤ 2^64 at fit
  unfold slotCount at listed fit
  unfold slotSize at fit
  have ptr : (slotAddress (table p s) index).toNat = (table p s).toNat + index * 112 := by
    unfold slotAddress slotSize
    have small : index * 112 < 2^64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega)]
  change (slotAddress (table p s) index + fieldOffset ep).toNat + 32 ≤ 2^64
  have small : (fieldOffset ep).toNat ≤ 32 := by cases ep <;> decide
  rw [BitVec.toNat_add, ptr, Nat.mod_eq_of_lt (by omega)]
  omega

theorem Frame.data {p : Placement} {s t : Machine} {base : Address} (entry : Entry p s base)
    (frame : Frame p s t) {address : Address} (inside : InputData p s address) :
    (view p t).byteAt address = (view p s).byteAt address := by
  have same := frame.outside (p.physical address) (fun ⟨loan, owns, eq⟩ =>
    entry.platform.disjoint address loan (.inr inside) owns eq)
  exact congrArg (fun b : Option (BitVec 8) => b.getD 0) same

theorem mappedBytes_equal (m n : LinuxMapping) (first : Address) (count : Nat)
    (same : ∀ i < count, m.byteAt (first + BitVec.ofNat 64 i) = n.byteAt (first + BitVec.ofNat 64 i)) :
    mappedBytes m first count = mappedBytes n first count := by
  induction count generalizing first with
  | zero => rfl
  | succ k ih =>
    have low : m.byteAt first = n.byteAt first := by
      have h := same 0 (by omega)
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h
    cases k with
    | zero => exact low
    | succ k =>
      unfold mappedBytes
      rw [low, ih]
      intro i fit
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact same (1 + i) (by omega)

theorem Frame.context {p : Placement} {s t : Machine} {base : Address} (entry : Entry p s base)
    (frame : Frame p s t) : mappedBytes (view p t) (context s) 8 = statePointer p s := by
  apply mappedBytes_equal
  exact fun i hi => frame.data entry (.inl (context_span entry i hi))

theorem marker_aligned {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i : Nat} (listed : i < slotCount) :
    (slotAddress (table p s) i + 64#64).toNat % 8 = 0 := by
  have fit := table_valid entry
  change (table p s).toNat + 256 * 112 ≤ 2^64 at fit
  change i < 256 at listed
  have align := entry.tableAligned
  unfold slotAddress slotSize
  have small : i * 112 < 2^64 := by omega
  have sum : (table p s).toNat + i * 112 < 2^64 := by omega
  have total : (table p s).toNat + i * 112 + 64 < 2^64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt sum]
  change ((table p s).toNat + i * 112 + 64) % 2^64 % 8 = 0
  rw [Nat.mod_eq_of_lt total]
  omega

theorem Frame.marker {p : Placement} {s t : Machine} {base : Address} (entry : Entry p s base)
    (frame : Frame p s t) {index : Nat} (listed : index < slotCount) :
    mappedBytes (view p t) (slotAddress (table p s) index + 64#64) 8 = (slotData p s index).marker := by
  apply mappedBytes_equal
  exact fun i hi => frame.data entry (.inr (.inl (table_span entry listed (off := 64) (width := 8) (by decide) i hi)))

end Discv5.SessionFind.RISCV64
