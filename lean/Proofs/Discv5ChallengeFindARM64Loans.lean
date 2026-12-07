import Proofs.Discv5ChallengeFindARM64Stack

namespace Discv5.ChallengeFind.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in savedBytes saved_length read_from_byte_grants)
open Discv5.ENREndpoint.ARM64 (canRead_same read64_same)

set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

theorem context_valid {s : State} (entry : Entry s) : (contextLoan s).Valid := by
  have h := entry.contextValid
  change (context s).toNat + 8 ≤ 2^64
  rw [context, BitVec.toNat_add]
  change ((s.readReg64 .x0).toNat + 8) % 2^64 + 8 ≤ 2^64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem clock_valid {s : State} (entry : Entry s) : (clockLoan s).Valid := by
  have h := entry.contextValid
  change (clockAddress s).toNat + 8 ≤ 2^64
  rw [clockAddress, BitVec.toNat_add]
  change ((s.readReg64 .x0).toNat + 24) % 2^64 + 8 ≤ 2^64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem table_valid {s : State} (entry : Entry s) : (tableLoan s).Valid := by
  have h := entry.tableValid
  change (table s).toNat + slotCount * slotSize ≤ 2^64
  rw [table, BitVec.toNat_add]
  change ((s.mem.read64 (context s)).toNat + challengesOffset) % 2^64 + slotCount * slotSize ≤ 2^64
  rw [Nat.mod_eq_of_lt (by unfold slotCount slotSize at h; omega)]
  exact h

theorem table_byte {s : State} (entry : Entry s) {index off : Nat} (listed : index < slotCount)
    (within : off < slotSize) :
    (tableLoan s).Contains (slotAddress (table s) index + BitVec.ofNat 64 off) := by
  unfold slotAddress
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply offset_in (table_valid entry)
  change index * slotSize + off < slotCount * slotSize
  unfold slotCount slotSize at *
  omega

theorem table_span {s : State} (entry : Entry s) {index off w : Nat} (listed : index < slotCount)
    (within : off + w ≤ slotSize) :
    ∀ i < w, (tableLoan s).Contains (slotAddress (table s) index + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact table_byte entry listed (by omega)

theorem spill_unchanged {s : State} (entry : Entry s) (n : Nat) (fits : n ≤ 6)
    {region : Region} (apart : region.Disjoint (stack s)) {address : Address}
    (inside : region.Contains address) :
    (s.mem.writeBytes (stack s).base (savedBytes s n)).cells address = s.mem.cells address :=
  stack_prefix_outside entry (by rw [saved_length]; omega) (apart _ inside)

theorem context_spill {s : State} (entry : Entry s) :
    let m := s.mem.writeBytes (stack s).base (savedBytes s 6)
    m.canRead (context s) 8 = true ∧ m.read64 (context s) = s.mem.read64 (context s) := by
  have same (i : Nat) (inside : i < 8) :
      (s.mem.writeBytes (stack s).base (savedBytes s 6)).cells (context s + BitVec.ofNat 64 i) =
        s.mem.cells (context s + BitVec.ofNat 64 i) :=
    spill_unchanged entry 6 (by decide) entry.stackContext (offset_in (context_valid entry) inside)
  exact ⟨(canRead_same _ _ same).trans entry.contextRead, read64_same _ same⟩

theorem clock_spill {s : State} (entry : Entry s) :
    let m := s.mem.writeBytes (stack s).base (savedBytes s 6)
    m.canRead (clockAddress s) 8 = true ∧ m.read64 (clockAddress s) = clock s := by
  have same (i : Nat) (inside : i < 8) :
      (s.mem.writeBytes (stack s).base (savedBytes s 6)).cells (clockAddress s + BitVec.ofNat 64 i) =
        s.mem.cells (clockAddress s + BitVec.ofNat 64 i) :=
    spill_unchanged entry 6 (by decide) entry.stackClock (offset_in (clock_valid entry) inside)
  exact ⟨(canRead_same _ _ same).trans entry.clockRead, read64_same _ same⟩

private theorem memory_byte_same (m n : Memory) (a : Address) (same : m.cells a = n.cells a) :
    m.read8 a = n.read8 a := by
  unfold Memory.read8
  rw [same]

theorem marker_spill {s : State} (entry : Entry s) {index : Nat} (listed : index < slotCount) :
    let m := s.mem.writeBytes (stack s).base (savedBytes s 6)
    let a := slotAddress (table s) index + 64#64
    m.canRead a 8 = true ∧ m.read64 a = s.mem.read64 a := by
  let address := slotAddress (table s) index + 64#64
  have same (i : Nat) (inside : i < 8) :
      (s.mem.writeBytes (stack s).base (savedBytes s 6)).cells (address + BitVec.ofNat 64 i) =
        s.mem.cells (address + BitVec.ofNat 64 i) :=
    spill_unchanged entry 6 (by decide) entry.stackTable (table_span entry listed (off := 64) (by decide) i inside)
  exact ⟨(canRead_same address 8 same).trans (entry.markerRead index listed), read64_same address same⟩

theorem identifier_spill {s : State} (entry : Entry s) {index : Nat} (listed : index < slotCount)
    (active : occupied s.mem (slotAddress (table s) index) = true) (i : Nat) (inside : i < 32) :
    let m := s.mem.writeBytes (stack s).base (savedBytes s 6)
    let a := slotAddress (table s) index + 0#64 + BitVec.ofNat 64 i
    m.canRead a 1 = true ∧ m.read8 a = s.mem.read8 a := by
  let address := slotAddress (table s) index + 0#64 + BitVec.ofNat 64 i
  have cells := spill_unchanged entry 6 (by decide) entry.stackTable
    (table_span entry listed (off := 0) (w := 32) (by decide) i inside)
  have same (j : Nat) (hj : j < 1) :
      (s.mem.writeBytes (stack s).base (savedBytes s 6)).cells (address + BitVec.ofNat 64 j) =
        s.mem.cells (address + BitVec.ofNat 64 j) := by
    have : j = 0 := by omega
    subst j
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact cells
  let m := s.mem.writeBytes (stack s).base (savedBytes s 6)
  change m.canRead address 1 = true ∧ m.read8 address = s.mem.read8 address
  exact ⟨(canRead_same address 1 same).trans (entry.identifierRead index listed active i inside),
    memory_byte_same m s.mem address cells⟩

theorem needle_spill {s : State} (entry : Entry s) (i : Nat) (inside : i < 32) :
    let m := s.mem.writeBytes (stack s).base (savedBytes s 6)
    let a := needle s + BitVec.ofNat 64 i
    m.canRead a 1 = true ∧ m.read8 a = s.mem.read8 a := by
  let address := needle s + BitVec.ofNat 64 i
  have cells := spill_unchanged entry 6 (by decide) entry.stackNeedle (offset_in entry.needleValid inside)
  have same (j : Nat) (hj : j < 1) :
      (s.mem.writeBytes (stack s).base (savedBytes s 6)).cells (address + BitVec.ofNat 64 j) =
        s.mem.cells (address + BitVec.ofNat 64 j) := by
    have : j = 0 := by omega
    subst j
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact cells
  let m := s.mem.writeBytes (stack s).base (savedBytes s 6)
  change m.canRead address 1 = true ∧ m.read8 address = s.mem.read8 address
  exact ⟨(canRead_same address 1 same).trans (entry.needleRead i inside),
    memory_byte_same m s.mem address cells⟩

theorem endpoint_slot_spill {s : State} (entry : Entry s) {index : Nat} (listed : index < slotCount)
    (active : occupied s.mem (slotAddress (table s) index) = true) (i : Nat) (inside : i < 32) :
    let m := s.mem.writeBytes (stack s).base (savedBytes s 6)
    let a := slotAddress (table s) index + 32#64 + BitVec.ofNat 64 i
    m.canRead a 1 = true ∧ m.read8 a = s.mem.read8 a := by
  let address := slotAddress (table s) index + 32#64 + BitVec.ofNat 64 i
  have cells := spill_unchanged entry 6 (by decide) entry.stackTable
    (table_span entry listed (off := 32) (w := 32) (by decide) i inside)
  have same (j : Nat) (hj : j < 1) :
      (s.mem.writeBytes (stack s).base (savedBytes s 6)).cells (address + BitVec.ofNat 64 j) =
        s.mem.cells (address + BitVec.ofNat 64 j) := by
    have : j = 0 := by omega
    subst j
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact cells
  let m := s.mem.writeBytes (stack s).base (savedBytes s 6)
  change m.canRead address 1 = true ∧ m.read8 address = s.mem.read8 address
  exact ⟨(canRead_same address 1 same).trans (entry.recordEndpointRead index listed active i inside),
    memory_byte_same m s.mem address cells⟩

theorem endpoint_spill {s : State} (entry : Entry s) (i : Nat) (inside : i < 32) :
    let m := s.mem.writeBytes (stack s).base (savedBytes s 6)
    let a := endpoint s + BitVec.ofNat 64 i
    m.canRead a 1 = true ∧ m.read8 a = s.mem.read8 a := by
  let address := endpoint s + BitVec.ofNat 64 i
  have cells := spill_unchanged entry 6 (by decide) entry.stackEndpoint (offset_in entry.endpointValid inside)
  have same (j : Nat) (hj : j < 1) :
      (s.mem.writeBytes (stack s).base (savedBytes s 6)).cells (address + BitVec.ofNat 64 j) =
        s.mem.cells (address + BitVec.ofNat 64 j) := by
    have : j = 0 := by omega
    subst j
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact cells
  let m := s.mem.writeBytes (stack s).base (savedBytes s 6)
  change m.canRead address 1 = true ∧ m.read8 address = s.mem.read8 address
  exact ⟨(canRead_same address 1 same).trans (entry.endpointRead i inside),
    memory_byte_same m s.mem address cells⟩

end Discv5.ChallengeFind.ARM64
