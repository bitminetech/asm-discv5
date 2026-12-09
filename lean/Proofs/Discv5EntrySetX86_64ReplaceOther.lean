import Proofs.Discv5EntrySetX86_64ReferenceCount
import Proofs.Discv5EntrySetX86_64ShiftSaved

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in writeN_outside)
open Discv5.Copy.X86_64 (readBytes_length writeBytes_frame)

set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

theorem slot_byte_inside {g : Grants} {s : Cpu} (entry : Entry g s) {i off : Nat}
    (fit : i < capacity) (inside : off < slotSize) :
    (slotPiece s i 0 slotSize).Contains (slotAddress s i+BitVec.ofNat 64 off) := by
  have valid := slot_valid entry fit (off:=0) (n:=slotSize) (by simp) (by decide)
  have base : (slotPiece s i 0 slotSize).base = slotAddress s i := by
    rw [slot_base_eq,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
  rw [← base]
  exact offset_in valid inside

theorem separate_slots {g : Grants} {s : Cpu} (entry : Entry g s) {i j : Nat}
    (ifit : i < capacity) (jfit : j < capacity) (different : i ≠ j) :
    (slotPiece s i 0 slotSize).Disjoint (slotPiece s j 0 slotSize) := by
  by_cases order : i < j
  · exact slots_disjoint entry ifit jfit order
  · intro a hi hj
    exact slots_disjoint entry jfit ifit (by omega) a hj hi

theorem sample_write_other {g : Grants} {s : Cpu} (entry : Entry g s) (m : Mem)
    {i j off : Nat} (ifit : i < capacity) (jfit : j < capacity) (different : i ≠ j)
    (inside : off < slotSize) (key : Bool) :
    (sampleWrite s m j key).read (slotAddress s i+BitVec.ofNat 64 off) =
      m.read (slotAddress s i+BitVec.ofNat 64 off) := by
  let addr := slotAddress s i+BitVec.ofNat 64 off
  have slotHit := slot_byte_inside entry ifit inside
  have tableHit := slot_subset entry ifit (off:=0) (n:=slotSize) (by simp) (by decide) _ slotHit
  unfold sampleWrite
  rw [writeBytes_frame]
  · rw [writeN_outside]
    intro a ha eq
    have stackHit := offset_in (entry.readValid (stack s) (by simp [readRegions])) (by change a < 80; omega)
    exact entry.stackApart (table s) (by simp) _ (eq.symm ▸ stackHit) tableHit
  · intro a ha eq
    rw [readBytes_length] at ha
    have dataHit := payload_in_table entry jfit key a ha
    have slotValid := slot_valid entry jfit (off:=0) (n:=slotSize) (by simp) (by decide)
    have offset : writeIndex key+a < slotSize := by
      cases key
      · have size := entry.values
        change valueLength s ≤ 64 at size
        change a < valueLength s at ha
        change 24+a < 96
        omega
      · have size := entry.keys.2
        change keyLength s ≤ 16 at size
        change a < keyLength s at ha
        change 8+a < 96
        omega
    have jHit := slot_byte_inside entry jfit offset
    rw [BitVec.add_assoc,← BitVec.ofNat_add] at eq
    exact separate_slots entry ifit jfit different _ slotHit (eq.symm ▸ jHit)

theorem length_write_other {g : Grants} {s : Cpu} (entry : Entry g s) (m : Mem)
    {i j off : Nat} (ifit : i < capacity) (jfit : j < capacity) (different : i ≠ j)
    (inside : off < slotSize) :
    (lengthWritten s j m).read (slotAddress s i+BitVec.ofNat 64 off) =
      m.read (slotAddress s i+BitVec.ofNat 64 off) := by
  have hit := slot_byte_inside entry ifit inside
  have tableHit := slot_subset entry ifit (off:=0) (n:=slotSize) (by simp) (by decide) _ hit
  have apart (a : Nat) (ha : a < 2) :
      slotAddress s i+BitVec.ofNat 64 off ≠ slotAddress s j+BitVec.ofNat 64 a := by
    intro eq
    exact separate_slots entry ifit jfit different _ hit (eq.symm ▸ slot_byte_inside entry jfit (by change a < 96; omega))
  change (((m.writeN (frame s+16#64) (slotAddress s j) 8).writeN (slotAddress s j)
    (Value.trunc .b s.regs.rdx) 1).writeN (slotAddress s j+1#64) (Value.trunc .b s.regs.r8) 1).read _ = _
  rw [writeN_outside]
  · rw [writeN_outside]
    · rw [writeN_outside]
      intro a ha eq
      exact entry.stackApart (table s) (by simp) _
        (eq.symm ▸ workspace_span entry (off:=16) (by decide) a ha) tableHit
    · intro a ha eq
      have z : a = 0 := by omega
      subst a
      exact apart 0 (by decide) (by simpa using eq)
  · intro a ha eq
    have z : a = 0 := by omega
    subst a
    exact apart 1 (by decide) (by simpa using eq)

/-- Replacing one key does not modify any other slot, including padding. -/
theorem replacement_other_slot {g : Grants} {s t : Cpu} {events : List Event}
    (entry : Entry g s) (same : (scan (input s).key (oldEntries s)).2 = true)
    (done : Completed s t events) {i off : Nat} (fit : i < capacity) (inside : off < slotSize)
    (different : i ≠ selected s) : slotByte s t.mem i off = slotByte s s.mem i off := by
  obtain ⟨u,v,_,outside,complete,_,_,_,mem,_⟩ := replace_run entry _root_.X86_64.discv5_copy.equal same
  obtain ⟨rfl,_⟩ := completed_unique entry done complete
  have chosenFit := selected_found entry same
  unfold slotByte
  rw [mem,sample_write_other entry _ fit chosenFit different inside false,
    sample_write_other entry _ fit chosenFit different inside true,
    length_write_other entry _ fit chosenFit different inside]
  congr 1
  apply outside
  intro stackHit
  have slotHit := slot_byte_inside entry fit inside
  have tableHit := slot_subset entry fit (off:=0) (n:=slotSize) (by simp) (by decide) _ slotHit
  exact entry.stackApart (table s) (by simp) _ stackHit tableHit

end Discv5.EntrySet.X86_64
