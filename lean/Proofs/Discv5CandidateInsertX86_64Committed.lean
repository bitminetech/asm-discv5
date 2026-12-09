import Proofs.Discv5CandidateInsertX86_64ResultGeometry

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in read_word_unchanged read_write_word)
open Discv5.Copy.X86_64 (readBytes)
set_option maxRecDepth 4096

theorem clear_count {a : Authority} {initial : Cpu} (entry : Entry a initial)
    {index : Nat} (bound : index < capacity) (m : Mem) :
    (m.writeSize .q (slot initial index + 104#64) 0).readSize .q (countAddress initial) =
      m.readSize .q (countAddress initial) := by
  apply read_word_unchanged
  intro j hj
  apply writeWordOutside _ _ _ _ (metadataValid entry bound)
  intro inside
  exact countSlotDisjoint entry bound _ (offset_in (countValid entry) hj) (metadataInSlot entry bound inside)

theorem committed_count {a : Authority} {initial : Cpu} (entry : Entry a initial)
    {index : Nat} (bound : index < capacity) (m : Mem) :
    (committedMemory initial index m).readSize .q (countAddress initial) =
      clampedWord (m.readSize .q (countAddress initial)) := by
  unfold committedMemory
  rw [read_write_word, clear_count entry bound]

theorem committed_other {a : Authority} {initial : Cpu} (entry : Entry a initial)
    {index j : Nat} (bound : index < capacity) (within : j < capacity) (different : j ≠ index) (m : Mem) :
    readBytes (committedMemory initial index m) (slot initial j) 112 = readBytes m (slot initial j) 112 := by
  apply readBytes_congr
  intro k hk
  have point := offset_in (slotExtentValid entry within (by decide : 112 ≤ 112)) hk
  unfold committedMemory
  rw [writeWordOutside _ _ _ _ (countValid entry)]
  · apply writeWordOutside _ _ _ _ (metadataValid entry bound)
    intro inside
    exact slotsDisjoint entry within bound different _ point (metadataInSlot entry bound inside)
  · intro inside
    exact countSlotDisjoint entry within _ inside point

theorem committed_front {a : Authority} {initial : Cpu} (entry : Entry a initial)
    {index : Nat} (bound : index < capacity) (m : Mem) :
    readBytes (committedMemory initial index m) (slot initial index) 104 = readBytes m (slot initial index) 104 := by
  apply readBytes_congr
  intro k hk
  have point := offset_in (slotExtentValid entry bound (by decide : 104 ≤ 112)) hk
  unfold committedMemory
  rw [writeWordOutside _ _ _ _ (countValid entry)]
  · apply writeWordOutside _ _ _ _ (metadataValid entry bound)
    intro inside
    exact metadataFrontDisjoint entry bound _ inside point
  · intro inside
    have full : (⟨slot initial index, 112⟩ : Region).Contains (slot initial index + BitVec.ofNat 64 k) := by
      exact offset_in (slotExtentValid entry bound (by decide : 112 ≤ 112)) (by change k < 112; omega)
    exact countSlotDisjoint entry bound _ inside full

theorem committed_status {a : Authority} {initial : Cpu} (entry : Entry a initial)
    {index : Nat} (bound : index < capacity) (m : Mem) :
    (committedMemory initial index m).readSize .q (slot initial index + 104#64) = 0 := by
  unfold committedMemory
  have same : ((m.writeSize .q (slot initial index + 104#64) 0).writeSize .q (countAddress initial)
      (clampedWord ((m.writeSize .q (slot initial index + 104#64) 0).readSize .q (countAddress initial)))).readSize .q
        (slot initial index + 104#64) = (m.writeSize .q (slot initial index + 104#64) 0).readSize .q (slot initial index + 104#64) := by
    apply read_word_unchanged
    intro j hj
    apply writeWordOutside _ _ _ _ (countValid entry)
    intro inside
    exact countSlotDisjoint entry bound _ inside (metadataInSlot entry bound (offset_in (metadataValid entry bound) hj))
  rw [same, read_write_word]

end Discv5.CandidateInsert.X86_64
