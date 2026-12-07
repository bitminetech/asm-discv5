import Proofs.Discv5RequestMatchARM64Stack

namespace Discv5.RequestMatch.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in savedBytes saved_length read_from_byte_grants)
open Discv5.ENREndpoint.ARM64 (canRead_same read64_same)

theorem context_valid {s : State} (entry : Entry s) : (contextLoan s).Valid := by
  have h := entry.contextValid
  change (context s).toNat + 8 ≤ 2^64
  rw [context, BitVec.toNat_add]
  change ((s.readReg64 .x0).toNat + 8) % 2^64 + 8 ≤ 2^64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem table_valid {s : State} (entry : Entry s) : (tableLoan s).Valid := by
  have h := entry.tableValid
  change (table s).toNat + slotCount * slotSize ≤ 2^64
  rw [table, BitVec.toNat_add]
  change ((s.mem.read64 (context s)).toNat + requestsOffset) % 2^64 + slotCount * slotSize ≤ 2^64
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

private theorem memory_byte_same (m n : Memory) (a : Address) (same : m.cells a = n.cells a) :
    m.read8 a = n.read8 a := by
  unfold Memory.read8
  rw [same]

theorem endpoint_valid {s : State} (entry : Entry s) : (endpointLoan s).Valid := by
  have h := entry.endpointValid
  change (endpoint s).toNat + 32 ≤ 2^64
  rw [endpoint, BitVec.toNat_add]
  change ((s.readReg64 .x0).toNat + 32) % 2^64 + 32 ≤ 2^64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem table_byte_read {s : State} (entry : Entry s) {index off : Nat} (listed : index < slotCount)
    (inside : off < slotSize) :
    s.mem.canRead (slotAddress (table s) index + BitVec.ofNat 64 off) 1 = true := by
  unfold slotAddress
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply entry.tableRead
  unfold slotCount slotSize at *
  omega

theorem table_span_read {s : State} (entry : Entry s) {index off width : Nat} (listed : index < slotCount)
    (fits : off + width ≤ slotSize) (j : Nat) (inside : j < width) :
    s.mem.canRead (slotAddress (table s) index + BitVec.ofNat 64 off + BitVec.ofNat 64 j) 1 = true := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact table_byte_read entry listed (by omega)

theorem table_spill_read {s : State} (entry : Entry s) {index off width : Nat} (listed : index < slotCount)
    (fits : off + width ≤ slotSize) :
    let m := s.mem.writeBytes (stack s).base (savedBytes s 6)
    m.canRead (slotAddress (table s) index + BitVec.ofNat 64 off) width = true := by
  have same (i : Nat) (inside : i < width) :=
    spill_unchanged entry 6 (by decide) entry.stackTable (table_span entry listed fits i inside)
  refine (canRead_same _ _ same).trans ?_
  exact read_from_byte_grants _ _ _ (table_span_read entry listed fits)

theorem table_word_same {s : State} (entry : Entry s) {index off : Nat} (listed : index < slotCount)
    (fits : off + 8 ≤ slotSize) :
    let m := s.mem.writeBytes (stack s).base (savedBytes s 6)
    m.read64 (slotAddress (table s) index + BitVec.ofNat 64 off) =
      s.mem.read64 (slotAddress (table s) index + BitVec.ofNat 64 off) :=
  read64_same _ (fun i hi => spill_unchanged entry 6 (by decide) entry.stackTable
    (table_span entry listed fits i hi))

theorem table_read8_same {s : State} (entry : Entry s) {index off : Nat} (listed : index < slotCount)
    (fits : off < slotSize) :
    let m := s.mem.writeBytes (stack s).base (savedBytes s 6)
    m.read8 (slotAddress (table s) index + BitVec.ofNat 64 off) =
      s.mem.read8 (slotAddress (table s) index + BitVec.ofNat 64 off) :=
  memory_byte_same _ _ _ (spill_unchanged entry 6 (by decide) entry.stackTable (table_byte entry listed fits))

theorem table_compare_spill {s : State} (entry : Entry s) {index off : Nat} (listed : index < slotCount)
    (fits : off + comparedSize ≤ slotSize) (i : Nat) (inside : i < comparedSize) :
    let m := s.mem.writeBytes (stack s).base (savedBytes s 6)
    let a := slotAddress (table s) index + BitVec.ofNat 64 off + BitVec.ofNat 64 i
    m.canRead a 1 = true ∧ m.read8 a = s.mem.read8 a := by
  have same := spill_unchanged entry 6 (by decide) entry.stackTable
    (table_span entry listed fits i inside)
  let a := slotAddress (table s) index + BitVec.ofNat 64 off + BitVec.ofNat 64 i
  exact ⟨(canRead_same a 1 (fun j hj => by
    have z : j = 0 := by omega
    subst j
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using same)).trans
    (table_span_read entry listed fits i inside), memory_byte_same _ _ _ same⟩

def compareAddress (s : State) (index : Nat) (ep : Bool) : Address :=
  slotAddress (table s) index + (if ep then 72#64 else 0#64)

def compareQuery (s : State) (ep : Bool) : Address :=
  if ep then endpoint s else nodeId s

theorem query_spill {s : State} (entry : Entry s) (ep : Bool) (i : Nat) (inside : i < comparedSize) :
    let m := s.mem.writeBytes (stack s).base (savedBytes s 6)
    let a := compareQuery s ep + BitVec.ofNat 64 i
    m.canRead a 1 = true ∧ m.read8 a = s.mem.read8 a := by
  let a := compareQuery s ep + BitVec.ofNat 64 i
  have same : (s.mem.writeBytes (stack s).base (savedBytes s 6)).cells a = s.mem.cells a := by
    cases ep
    · exact spill_unchanged entry 6 (by decide) entry.stackId (offset_in entry.idValid inside)
    · exact spill_unchanged entry 6 (by decide) entry.stackEndpoint (offset_in (endpoint_valid entry) inside)
  have allowed : s.mem.canRead a 1 = true := by
    cases ep
    · exact entry.idRead i inside
    · exact entry.endpointRead i inside
  exact ⟨(canRead_same a 1 (fun j hj => by
    have z : j = 0 := by omega
    subst j
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using same)).trans allowed,
    memory_byte_same _ _ _ same⟩

end Discv5.RequestMatch.ARM64
