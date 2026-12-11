import ImportedProofs.Discv5ChallengeNew.ARM64.Fields

namespace Discv5.ChallengeNew.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)
open Discv5.Reseed.ARM64 (frameMem read64_eq_of_cells writeWords_outside)

set_option maxRecDepth 14000
set_option maxHeartbeats 4400000

theorem slot_at_no_stack {s : State} {sha calls} (entry : Entry s sha calls)
    {j off n : Nat} (fit : j < 136) (inside : off+n≤704) :
    ¬(regionSlice (stackBytes s) off n).Contains (challenge s + BitVec.ofNat 64 j) :=
  fun h => entry.stackSlot _ ⟨regionSlice_inside _ _ _ (stack_valid entry) inside _ h, slot_offset_in entry fit⟩

theorem slot_at_no_counter {s : State} {sha calls} (entry : Entry s sha calls)
    {j : Nat} (fit : j < 136) :
    ¬(counterBytes s).Contains (challenge s + BitVec.ofNat 64 j) :=
  fun h => entry.slotCounter _ ⟨slot_offset_in entry fit, h⟩

theorem counter_after_cells {s : State} {a b : Memory} {sha calls} (entry : Entry s sha calls)
    (cells : ∀ p, (counterBytes s).Contains p → b.cells p = a.cells p) :
    b.read64 (counterAddress s) = a.read64 (counterAddress s) := by
  apply read64_eq_of_cells
  intro i
  exact cells _ (caller_region_contains_offset _ entry.counterValid i.val i.isLt)

theorem counter_after_save {s : State} {sha calls} (entry : Entry s sha calls) :
    (frameMem s 96#64).read64 (counterAddress s) = (input s).randomCounter := by
  apply counter_after_cells entry
  intro p near
  apply writeWords_outside
  change 96 ≤ (p - (frameLoan s).base).toNat
  apply caller_outside_delta (frameLoan s) (local_stack_valid entry)
  exact fun hit => entry.stackCounter p ⟨frame_inside entry hit, near⟩

theorem counter_after_slot {s : State} {sha calls} (entry : Entry s sha calls)
    (m : Memory) (off : Nat) (bytes : List Byte) (fit : off + bytes.length ≤ 136) :
    (m.writeBytes (challenge s + BitVec.ofNat 64 off) bytes).read64 (counterAddress s) =
      m.read64 (counterAddress s) := by
  apply counter_after_cells entry
  intro p near
  apply Copy.ARM64.writeBytes_outside
  intro hit
  have valid := regionSlice_valid (slotLoan s) off bytes.length entry.slotValid fit
  exact entry.slotCounter p ⟨regionSlice_inside _ _ _ entry.slotValid fit p (within_region valid hit), near⟩

theorem source_bytes {s : State} {sha calls} (entry : Entry s sha calls) {m : Memory}
    (frame : Frame s m) {r : Region} (src : r ∈ dataRegions s) {len : Nat} (fit : len ≤ r.bytes) :
    Copy.ARM64.readBytes m r.base len = Copy.ARM64.readBytes s.mem r.base len := by
  have source := bytesAt_readBytes s.mem r.base len
  have stable := source.transfer (b := m) (fun j hj => frame.keepsShared entry
    (shared_data src (caller_region_contains_offset _ (entry.readValid r src) j
      (by rw [Copy.ARM64.readBytes_length] at hj; omega))))
  have got := stable.to_copy
  rwa [Copy.ARM64.readBytes_length] at got

theorem normal_bytes {m : Memory} {a : Word} {n : Nat} :
    Copy.ARM64.readBytes m a n = List.ofFn (fun i : Fin n => m.read8 (a + BitVec.ofNat 64 i.val)) := by
  have exact := bytesAt_readBytes m a n
  apply List.ext_getElem (by simp [Copy.ARM64.readBytes_length])
  intro i hi hlist
  rw [List.getElem_ofFn, ← getElem!_pos (Copy.ARM64.readBytes m a n) i hi, ← exact i hi]

theorem reads_equal {m : Memory} {a : Word} {n : Nat} :
    m.readBytes a n = Copy.ARM64.readBytes m a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [Memory.readBytes, Copy.ARM64.readBytes, ih]

end Discv5.ChallengeNew.ARM64
