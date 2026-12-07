import Proofs.Discv5NodeRemoveRISCV64Run
import Proofs.Discv5NodeRemoveARM64Layout

namespace Discv5.Model.NodeRemove.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.Reference.NodeCount (slotAddress slotSize slots)
open Discv5.Reference.NodeRemove (qualifies scan scan_congr)
open Discv5.Model.NodeRemove.ARM64 (tableExtent slotInside byteDistinct slot_nonzero)

theorem tableByte {place : Placement} {s : Machine} {i k off j : Nat}
    (entry : CallEntry place s i) (inside : k < slots) (within : off + j < slotSize) :
    (tableRegion place s).Contains
      (slotAddress (tableBase (place.mapping s) s) k + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact slotInside entry.tableValid inside within

theorem tableSpan {place : Placement} {s : Machine} {i k off width : Nat} (entry : CallEntry place s i)
    (inside : k < slots) (size : off + width ≤ slotSize) :
    Span (tableRegion place s) (slotAddress (tableBase (place.mapping s) s) k + BitVec.ofNat 64 off) width :=
  fun _ j => tableByte entry inside (by omega)

theorem contextSpan {place : Placement} {s : Machine} {i off : Nat}
    (entry : CallEntry place s i) (size : off + 8 ≤ 32) :
    Span (contextRegion s) (scratch s + BitVec.ofNat 64 off) 8 := by
  intro j hj
  rw [address_offset]
  exact region_contains_offset _ entry.contextValid _ (show off + j < 32 by omega)

theorem add_aligned (a : Address) (off : Nat) (first : a.toNat % 8 = 0)
    (second : off % 8 = 0) : (a + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), first, second]

theorem slot_aligned (root : Address) (i : Nat) (ha : root.toNat % 8 = 0) :
    (slotAddress root i).toNat % 8 = 0 := by
  apply add_aligned root _ ha
  unfold slotSize
  omega

theorem tableLease {place : Placement} {s : Machine} {i : Nat} (entry : CallEntry place s i) :
    TableLease (contextRegion s) (tableRegion place s) (tableBase (place.mapping s) s) where
  marker _ h := .inr (tableSpan entry h (off := 104) (by decide))
  bucket _ h := .inr (tableSpan entry h (off := 105) (by decide))
  added j h := ⟨.inr (tableSpan entry h (off := 120) (by decide)),
    add_aligned _ 120 (slot_aligned _ j entry.tableAligned) (by decide)⟩
  nonzero _ h := slot_nonzero entry.tableValid entry.tableNonzero h

theorem mappedBytes_congr_at {m n : LinuxMapping} (a : Address) (width : Nat)
    (same : ∀ j < width, m.byteAt (a + BitVec.ofNat 64 j) = n.byteAt (a + BitVec.ofNat 64 j)) :
    mappedBytes m a width = mappedBytes n a width := by
  induction width generalizing a with
  | zero => rfl
  | succ width ih =>
    have first : m.byteAt a = n.byteAt a := by
      simpa only [BitVec.add_zero] using same 0 (by omega)
    cases width with
    | zero => exact first
    | succ width =>
      have rest := ih (a + 1#64) (fun j hj => by
        rw [show a + 1#64 + BitVec.ofNat 64 j = a + BitVec.ofNat 64 (1 + j) from address_offset a 1 j]
        exact same (1 + j) (by omega))
      change (mappedBytes m (a + 1#64) (width + 1) ++ m.byteAt a) =
        (mappedBytes n (a + 1#64) (width + 1) ++ n.byteAt a)
      rw [rest, first]

theorem patch_byte_same (place : Placement) (s : Machine) (p : Address) (value : BitVec 8) :
    (place.mapping (patchRAM s (place.backing p) value)).byteAt p = value := by
  simp [Placement.mapping, physicalByte, patchRAM, Std.ExtHashMap.getElem?_insert]

theorem patch_byte_other (place : Placement) (s : Machine) (write read : Address) (v : BitVec 8)
    (different : place.backing read ≠ place.backing write) :
    (place.mapping (patchRAM s (place.backing write) v)).byteAt read = (place.mapping s).byteAt read := by
  have diff : (place.backing write).toNat ≠ (place.backing read).toNat :=
    fun eq => different (BitVec.eq_of_toNat_eq eq.symm)
  unfold Placement.mapping physicalByte patchRAM
  dsimp only
  simp only [Std.ExtHashMap.getElem?_insert, beq_iff_eq, if_neg diff]

theorem clear_scan_unchanged {place : Placement} {s : Machine} {index : Nat} (entry : CallEntry place s index)
    (member : initialMarker place s = 1#8) (bucket : BitVec 8) :
    scan (slotAt (place.mapping (clear place s)) (tableBase (place.mapping s) s)) bucket slots =
      scan (inputData place s) bucket slots := by
  let table := tableBase (place.mapping s) s
  have clears : (tableRegion place s).Contains (removed s + 104#64) := by
    rw [entry.selected]
    exact slotInside entry.tableValid entry.inside (by decide)
  have other (v : Address) (inside : (tableRegion place s).Contains v) (apart : v ≠ removed s + 104#64) :
      (place.mapping (clear place s)).byteAt v = (place.mapping s).byteAt v :=
    patch_byte_other place s _ _ _ (fun eq => apart (entry.env.platform.writeInjective _ _ inside clears eq))
  have label (i : Nat) (hi : i < slots) :
      (slotAt (place.mapping (clear place s)) table i).bucket = ((inputData place s) i).bucket := by
    apply other
    · exact slotInside entry.tableValid hi (by decide)
    · rw [entry.selected]
      exact byteDistinct entry.tableValid hi entry.inside (by decide) (by decide) (by decide)
  have age (i : Nat) (hi : i < slots) :
      (slotAt (place.mapping (clear place s)) table i).added = ((inputData place s) i).added := by
    apply mappedBytes_congr_at
    intro j hj
    apply other _ (tableByte entry hi (off := 120) (by unfold slotSize; omega))
    rw [entry.selected, address_offset (slotAddress table i) 120 j]
    exact byteDistinct entry.tableValid hi entry.inside (by unfold slotSize; omega) (by decide) (by omega)
  apply scan_congr _ age
  intro i hi
  unfold qualifies
  rw [label i hi]
  change (((place.mapping (clear place s)).byteAt (slotAddress table i + 104#64) == 2#8) &&
    (((inputData place s) i).bucket == bucket)) =
    (((place.mapping s).byteAt (slotAddress table i + 104#64) == 2#8) &&
      (((inputData place s) i).bucket == bucket))
  by_cases same : slotAddress table i + 104#64 = removed s + 104#64
  · rw [same, clear, patch_byte_same, show (place.mapping s).byteAt (removed s + 104#64) = 1#8 from member]
    rfl
  · rw [other _ (slotInside entry.tableValid hi (by decide)) same]

end Discv5.Model.NodeRemove.RISCV64
