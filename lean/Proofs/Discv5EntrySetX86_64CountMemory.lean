import Proofs.Discv5EntrySetX86_64SavedMemory

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in writeN_outside)
open Discv5.Copy.X86_64 (writeBytes_frame readBytes_length)

set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

theorem count_slot_apart {g : Grants} {s : Cpu} (entry : Entry g s) {i a b : Nat}
    (fit : i < capacity) (ha : a < 8) (hb : b < slotSize) :
    countAddress s + BitVec.ofNat 64 a ≠ slotAddress s i + BitVec.ofNat 64 b := by
  have valid := entry.readValid (table s) (by simp [readRegions])
  have base : (slotAddress s i).toNat = (countAddress s).toNat + 8 + i*slotSize := by
    have off : 8+i*slotSize < (table s).size := by
      change 8+i*96 < 8+16*96
      change i < 16 at fit
      omega
    have equal := slot_base_eq s i 0 slotSize
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at equal
    rw [← equal]
    change (countAddress s + BitVec.ofNat 64 (8+i*slotSize)).toNat = _
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    change (countAddress s).toNat + (8+capacity*slotSize) ≤ 2^64 at valid
    change 8+i*slotSize < 8+capacity*slotSize at off
    rw [Nat.mod_eq_of_lt (by omega : 8+i*slotSize < 2^64),
      Nat.mod_eq_of_lt (by omega : (countAddress s).toNat+(8+i*slotSize) < 2^64)]
    omega
  intro same
  have address := congrArg BitVec.toNat same
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at address
  rw [base] at address
  change (countAddress s).toNat + (8+capacity*slotSize) ≤ 2^64 at valid
  change i < 16 at fit
  change b < 96 at hb
  simp only [capacity,slotSize] at valid base address
  rw [Nat.mod_eq_of_lt (by omega : a < 2^64),Nat.mod_eq_of_lt (by omega : b < 2^64),
    Nat.mod_eq_of_lt (by omega : (countAddress s).toNat+a < 2^64),
    Nat.mod_eq_of_lt (by omega : (countAddress s).toNat+8+i*96+b < 2^64)] at address
  omega

theorem count_byte_table {g : Grants} {s : Cpu} (entry : Entry g s) {a : Nat} (ha : a < 8) :
    (table s).Contains (countAddress s+BitVec.ofNat 64 a) := by
  apply offset_in (entry.readValid (table s) (by simp [readRegions]))
  change a < 8+capacity*slotSize
  omega

theorem sample_write_count {g : Grants} {s : Cpu} (entry : Entry g s) (m : Mem) {i : Nat}
    (fit : i < capacity) (key : Bool) :
    (sampleWrite s m i key).readSize .q (countAddress s) = m.readSize .q (countAddress s) := by
  change (sampleWrite s m i key).readN (countAddress s) 8 = m.readN (countAddress s) 8
  apply Mem.readN_congr
  intro a ha
  unfold sampleWrite
  rw [writeBytes_frame]
  · rw [writeN_outside]
    intro b hb eq
    have stackHit := offset_in (entry.readValid (stack s) (by simp [readRegions])) (by change b < 80; omega)
    exact entry.stackApart (table s) (by simp) _ (eq.symm ▸ stackHit) (count_byte_table entry ha)
  · intro b hb eq
    rw [readBytes_length] at hb
    have bound : writeIndex key + b < slotSize := by
      cases key
      · have size := entry.values
        change valueLength s ≤ 64 at size
        change b < valueLength s at hb
        change 24+b < 96
        omega
      · have size := entry.keys.2
        change keyLength s ≤ 16 at size
        change b < keyLength s at hb
        change 8+b < 96
        omega
    apply count_slot_apart entry fit ha bound
    rw [BitVec.add_assoc,← BitVec.ofNat_add] at eq
    exact eq

theorem length_write_count {g : Grants} {s : Cpu} (entry : Entry g s) (m : Mem) {i : Nat}
    (fit : i < capacity) :
    (lengthWritten s i m).readSize .q (countAddress s) = m.readSize .q (countAddress s) := by
  change (lengthWritten s i m).readN (countAddress s) 8 = m.readN (countAddress s) 8
  apply Mem.readN_congr
  intro a ha
  change (((m.writeN (frame s+16#64) (slotAddress s i) 8).writeN (slotAddress s i)
    (Value.trunc .b s.regs.rdx) 1).writeN (slotAddress s i+1#64) (Value.trunc .b s.regs.r8) 1).read _ = _
  rw [writeN_outside]
  · rw [writeN_outside]
    · rw [writeN_outside]
      intro b hb eq
      exact entry.stackApart (table s) (by simp) _
        (eq.symm ▸ workspace_span entry (off:=16) (by decide) b hb) (count_byte_table entry ha)
    · intro b hb eq
      have z : b = 0 := by omega
      subst b
      exact count_slot_apart entry fit ha (b:=0) (by decide) (by simpa using eq)
  · intro b hb eq
    have z : b = 0 := by omega
    subst b
    exact count_slot_apart entry fit ha (b:=1) (by decide) (by simpa using eq)

end Discv5.EntrySet.X86_64
