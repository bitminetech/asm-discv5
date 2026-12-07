import Proofs.Discv5ChallengeFindRISCV64Fetch
import Proofs.Discv5ByteEqualRISCV64Fetch

namespace Discv5.ChallengeFind.RISCV64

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
  change (statePointer p s + BitVec.ofNat 64 challengesOffset).toNat + slotCount * slotSize ≤ 2^64
  have h : (statePointer p s + BitVec.ofNat 64 challengesOffset).toNat =
      (statePointer p s).toNat + challengesOffset := by
    rw [BitVec.toNat_add, show (BitVec.ofNat 64 challengesOffset).toNat = challengesOffset from rfl,
      Nat.mod_eq_of_lt (by unfold slotCount slotSize challengesOffset at *; omega)]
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
  have ptr : (slotAddress (table p s) index).toNat = (table p s).toNat + index * 136 := by
    unfold slotAddress slotSize
    have small : index * 136 < 2^64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt (by omega)]
  change (slotAddress (table p s) index + fieldOffset ep).toNat + 32 ≤ 2^64
  have small : (fieldOffset ep).toNat ≤ 32 := by cases ep <;> decide
  rw [BitVec.toNat_add, ptr, Nat.mod_eq_of_lt (by omega)]
  omega

theorem Frame.data {p : Placement} {s t : Machine} {base : Address} (entry : Entry p s base)
    (frame : Frame p s t) {address : Address} (inside : InputData p s address)
    (fixed : ∀ i < slotCount, ¬(sentLoan p s i).Contains address) :
    (view p t).byteAt address = (view p s).byteAt address := by
  have same := frame.outside (p.physical address) (fun ⟨loan, owns, eq⟩ =>
    match owns with
    | .inl stack => entry.platform.disjoint address loan (.inr inside) stack eq
    | .inr ⟨i, hi, sent⟩ =>
      entry.platform.sentDataApart address loan (.inr (.inl inside)) i hi sent
        (fun same => fixed i hi (same.symm ▸ sent)) eq)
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

theorem clock_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (clockLoan s).Valid := by
  have extent := entry.contextValid
  change (scratch s + 24#64).toNat + 8 ≤ 2^64
  rw [BitVec.toNat_add, show (24#64).toNat = 24 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

theorem clock_span {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    Span (clockLoan s) (clockAddress s) 8 :=
  fun i hi => region_contains_offset (clockLoan s) (clock_valid entry) i hi

theorem Frame.context {p : Placement} {s t : Machine} {base : Address} (entry : Entry p s base)
    (frame : Frame p s t) : mappedBytes (view p t) (context s) 8 = statePointer p s := by
  apply mappedBytes_equal
  intro i hi
  have here := context_span entry i hi
  exact frame.data entry (.inl (.inl here))
    (fun k hk hit => (entry.platform.sentQueryApart k hk _ hit).2.2.2 here)

theorem Frame.clock {p : Placement} {s t : Machine} {base : Address} (entry : Entry p s base)
    (frame : Frame p s t) : mappedBytes (view p t) (clockAddress s) 8 = RISCV64.clock p s := by
  apply mappedBytes_equal
  intro i hi
  have here := clock_span entry i hi
  exact frame.data entry (.inl (.inr here))
    (fun k hk hit => (entry.platform.sentQueryApart k hk _ hit).2.2.1 here)

theorem marker_aligned {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i : Nat} (listed : i < slotCount) :
    (slotAddress (table p s) i + 64#64).toNat % 8 = 0 := by
  have fit := table_valid entry
  change (table p s).toNat + 32 * 136 ≤ 2^64 at fit
  change i < 32 at listed
  have align := entry.tableAligned
  unfold slotAddress slotSize
  have small : i * 136 < 2^64 := by omega
  have sum : (table p s).toNat + i * 136 < 2^64 := by omega
  have total : (table p s).toNat + i * 136 + 64 < 2^64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt sum]
  change ((table p s).toNat + i * 136 + 64) % 2^64 % 8 = 0
  rw [Nat.mod_eq_of_lt total]
  omega

theorem table_offset_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) {i off : Nat}
    (listed : i < slotCount) (within : off < slotSize) :
    (slotAddress (table p s) i + BitVec.ofNat 64 off).toNat = (table p s).toNat + i * slotSize + off := by
  have tableFits := table_valid entry
  change (table p s).toNat + slotCount * slotSize ≤ 2^64 at tableFits
  unfold slotCount slotSize at *
  unfold slotAddress slotSize
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i * 136 < 2^64), Nat.mod_eq_of_lt (by omega : off < 2^64),
    Nat.mod_eq_of_lt (by omega : (table p s).toNat + i * 136 < 2^64),
    Nat.mod_eq_of_lt (by omega : (table p s).toNat + i * 136 + off < 2^64)]

theorem sent_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) {i : Nat} (listed : i < slotCount) :
    (sentLoan p s i).Valid := by
  have valid := table_valid entry
  change (table p s).toNat + slotCount * slotSize ≤ 2^64 at valid
  change (slotAddress (table p s) i + BitVec.ofNat 64 64).toNat + 8 ≤ 2^64
  rw [table_offset_nat entry listed (by decide)]
  unfold slotCount slotSize at *
  omega

theorem sent_inside_table {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) {i : Nat} (listed : i < slotCount)
    {a : Address} (inside : (sentLoan p s i).Contains a) : (tableLoan p s).Contains a := by
  change (slotAddress (table p s) i + BitVec.ofNat 64 64).toNat ≤ a.toNat ∧
    a.toNat < (slotAddress (table p s) i + BitVec.ofNat 64 64).toNat + 8 at inside
  rw [table_offset_nat entry listed (by decide)] at inside
  change (table p s).toNat ≤ a.toNat ∧ a.toNat < (table p s).toNat + slotCount * slotSize
  unfold slotCount slotSize at *
  omega

theorem sent_disjoint {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) {i j : Nat}
    (listed : i < slotCount) (other : j < slotCount) (different : i ≠ j) :
    (sentLoan p s i).Disjoint (sentLoan p s j) := by
  intro address ha hb
  change (slotAddress (table p s) i + BitVec.ofNat 64 64).toNat ≤ address.toNat ∧
    address.toNat < (slotAddress (table p s) i + BitVec.ofNat 64 64).toNat + 8 at ha
  change (slotAddress (table p s) j + BitVec.ofNat 64 64).toNat ≤ address.toNat ∧
    address.toNat < (slotAddress (table p s) j + BitVec.ofNat 64 64).toNat + 8 at hb
  rw [table_offset_nat entry listed (by decide)] at ha
  rw [table_offset_nat entry other (by decide)] at hb
  unfold slotSize at *
  omega

theorem sent_avoids_fields {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) {i j off : Nat}
    (listed : i < slotCount) (other : j < slotCount) (field : off < 64) :
    ¬ (sentLoan p s i).Contains (slotAddress (table p s) j + BitVec.ofNat 64 off) := by
  intro inside
  change (slotAddress (table p s) i + BitVec.ofNat 64 64).toNat ≤
      (slotAddress (table p s) j + BitVec.ofNat 64 off).toNat ∧
    (slotAddress (table p s) j + BitVec.ofNat 64 off).toNat <
      (slotAddress (table p s) i + BitVec.ofNat 64 64).toNat + 8 at inside
  rw [table_offset_nat entry listed (by decide), table_offset_nat entry other (by unfold slotSize; omega)] at inside
  unfold slotSize at *
  omega

theorem sent_not_stack {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i : Nat} (listed : i < slotCount) {a : Address} (inside : (sentLoan p s i).Contains a) :
    ¬(stack s).Contains a :=
  fun stack => (entry.stackApart a stack).2 (.inr (.inl (sent_inside_table entry listed inside)))

theorem slot_nonzero {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i : Nat} (listed : i < slotCount) : slotAddress (table p s) i ≠ 0#64 := by
  intro eq
  have h := table_offset_nat entry listed (off := 0) (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, eq] at h
  have zero : (table p s).toNat = 0 := by change 0 = _ at h; omega
  exact entry.tableNonzero (BitVec.eq_of_toNat_eq zero)

end Discv5.ChallengeFind.RISCV64
