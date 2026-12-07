import Proofs.Discv5CandidateFindX86_64Stack

namespace Discv5.CandidateFind.X86_64

open X86 Discv5.Baseline Discv5.Reference.CandidateFind
open Discv5.Bucket.X86_64 (offset_in read_word_unchanged spillAddress)

theorem count_span {a : Authority} {s : Cpu} (entry : Entry a s) (i : Nat) (inside : i < 8) :
    (tableLoan s).Contains (countAddress s + BitVec.ofNat 64 i) := by
  unfold countAddress
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in entry.tableValid (show 48 + i < 1848 by omega)

theorem id_span {a : Authority} {s : Cpu} (entry : Entry a s) {index : Nat} (inside : index < capacity)
    (i : Nat) (within : i < 32) :
    (tableLoan s).Contains (slotAddress (lookup s) index + BitVec.ofNat 64 i) := by
  unfold slotAddress
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in entry.tableValid (show arrayOffset + index * slotSize + i < lookupSize by
    unfold capacity at inside
    unfold lookupSize arrayOffset slotSize capacity
    omega)

theorem id_valid {a : Authority} {s : Cpu} (entry : Entry a s) {index : Nat} (inside : index < capacity) :
    (Region.mk (slotAddress (lookup s) index) 32).Valid := by
  have extent := entry.tableValid
  change (lookup s).toNat + lookupSize ≤ 2^64 at extent
  change (slotAddress (lookup s) index).toNat + 32 ≤ 2^64
  unfold lookupSize capacity arrayOffset slotSize at extent
  unfold capacity at inside
  unfold slotAddress arrayOffset slotSize
  have small : 56 + index * 112 < 2^64 := by omega
  have noWrap : (lookup s).toNat + (56 + index * 112) < 2^64 := by omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt noWrap]
  omega

theorem Frame.countWord {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m) :
    m.readSize .q (countAddress s) = s.mem.readSize .q (countAddress s) := by
  apply read_word_unchanged
  intro i hi
  exact frame _ (fun stackHit => (entry.stackSeparate _ stackHit).2.2.2.1 (count_span entry i hi))

theorem Frame.idByte {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m)
    {index : Nat} (present : index < capacity) (i : Nat) (within : i < 32) :
    m.read (slotAddress (lookup s) index + BitVec.ofNat 64 i) = slotData s index i := by
  unfold slotData
  exact frame _ (fun stackHit => (entry.stackSeparate _ stackHit).2.2.2.1 (id_span entry present i within))

theorem Frame.query {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m)
    (i : Nat) (within : i < 32) :
    m.read (needle s + BitVec.ofNat 64 i) = request s i := by
  unfold request
  apply frame
  intro stackHit
  exact (entry.stackSeparate _ stackHit).2.2.1 (offset_in entry.needleValid within)

theorem Frame.continuation {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m) :
    m.readSize .q s.regs.rsp = continuation s := by
  unfold Discv5.CandidateFind.X86_64.continuation
  apply read_word_unchanged
  intro i hi
  exact frame _ (fun stackHit => (entry.stackSeparate _ stackHit).2.2.2.2 (offset_in entry.returnSlotValid hi))

theorem call_slot_valid {a : Authority} {s : Cpu} (entry : Entry a s) :
    (Region.mk (spillAddress s 8) 8).Valid := by
  change (spillAddress s 8).toNat + 8 ≤ 2^64
  rw [slot_nat entry (by decide)]
  have enough := entry.stackLower
  have top := s.regs.rsp.isLt
  omega

theorem call_slot_aligned {a : Authority} {s : Cpu} (entry : Entry a s) :
    (spillAddress s 8).toNat % 16 = 8 := by
  rw [slot_nat entry (by decide)]
  have enough := entry.stackLower
  have aligned := entry.stackAligned
  omega

end Discv5.CandidateFind.X86_64
