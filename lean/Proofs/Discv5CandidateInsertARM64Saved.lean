import Proofs.Discv5CandidateInsertARM64Commit

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in saved_pair read_from_byte_grants slot_second wordBytes write64_bytes)
open Discv5.Copy.ARM64 (writeBytes_outside readBytes_length)
open Discv5.ENREndpoint.ARM64 (read64_same)
open Discv5.Zero.ARM64 (Within)

def SavedFrame (initial : State) (memory : Memory) : Prop :=
  ∀ p, (frame initial).Contains p → memory.cells p = (spilled initial).cells p

theorem table_in_lookup {initial : State} (entry : Entry initial) {p : Address}
    (inside : (tableLoan initial).Contains p) : (lookupLoan initial).Contains p := by
  change (countAddress initial).toNat ≤ p.toNat ∧ p.toNat < (countAddress initial).toNat + 1800 at inside
  change (lookup initial).toNat ≤ p.toNat ∧ p.toNat < (lookup initial).toNat + 1848
  rw [count_address_nat entry] at inside
  omega

theorem SavedFrame.write {initial : State} {m : Memory} (stable : SavedFrame initial m) (entry : Entry initial)
    {a : Address} {payload : List (BitVec 8)} (inside : ∀ p, Within a payload.length p → (tableLoan initial).Contains p) :
    SavedFrame initial (m.writeBytes a payload) := by
  intro p inFrame
  have outside : ¬Within a payload.length p := fun hit =>
    entry.stackLookup p (table_in_lookup entry (inside p hit)) (frame_within_stack entry inFrame)
  exact (writeBytes_outside m a p payload outside).trans (stable p inFrame)

theorem saved_frame_after_find {initial s t : State} (entry : Entry initial) (called : FindReturned initial s t) :
    SavedFrame initial t.mem :=
  fun p inside => called.outerFrame p fun nested => nested_disjoint entry p nested inside

theorem SavedFrame.after_shift {initial : State} {m : Memory} (stable : SavedFrame initial m) (entry : Entry initial)
    (last steps : Nat) (valid : last < capacity) : SavedFrame initial (shiftTail initial last steps m) := by
  intro p inFrame
  have outside : ∀ i < capacity, ¬Within (slot initial i) 112 p := by
    intro i valid hit
    exact entry.stackLookup p (table_in_lookup entry (slot_contains entry valid (by decide) hit))
      (frame_within_stack entry inFrame)
  exact (shiftTail_outside_slots last steps valid m outside).trans (stable p inFrame)

theorem stack_read {initial : State} (entry : Entry initial) {off width : Nat} (fits : off + width ≤ 96) :
    initial.mem.canRead ((frame initial).base + BitVec.ofNat 64 off) width = true := by
  apply read_from_byte_grants
  intro i hi
  rw [frame_offset, BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact entry.stackRead _ (by omega)

theorem frame_word {initial : State} (entry : Entry initial) {m : Memory} (stable : SavedFrame initial m)
    {k : Nat} (bound : k < 12) :
    m.read64 (Discv5.Bucket.ARM64.slot (frame initial).base k) =
      (spilled initial).read64 (Discv5.Bucket.ARM64.slot (frame initial).base k) := by
  apply read64_same
  intro i hi
  apply stable
  rw [Discv5.Bucket.ARM64.slot, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in (frame_valid entry) (by change 8*k + i < 96; omega)

theorem saved_values {initial : State} (entry : Entry initial) {m : Memory} (stable : SavedFrame initial m)
    {k : Nat} (bound : k < 6) :
    m.read64 (Discv5.Bucket.ARM64.slot (frame initial).base (2*k)) =
        initial.readReg64 (Discv5.Bucket.ARM64.saveOrder k).1 ∧
      m.read64 (Discv5.Bucket.ARM64.slot (frame initial).base (2*k+1)) =
        initial.readReg64 (Discv5.Bucket.ARM64.saveOrder k).2 := by
  obtain ⟨a, b⟩ := saved_pair initial 6 (by decide) bound
  exact ⟨(frame_word entry stable (by omega)).trans a, (frame_word entry stable (by omega)).trans b⟩

end Discv5.CandidateInsert.ARM64
