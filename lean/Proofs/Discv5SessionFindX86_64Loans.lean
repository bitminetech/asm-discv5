import Proofs.Discv5SessionFindX86_64Stack

namespace Discv5.SessionFind.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in read_word_unchanged spillAddress)

theorem context_valid {a : Authority} {s : Cpu} (entry : Entry a s) : (contextLoan s).Valid := by
  have extent := entry.contextValid
  change (context s).toNat + 8 ≤ 2^64
  rw [context, BitVec.toNat_add]
  change (s.regs.rdi.toNat + 8) % 2^64 + 8 ≤ 2^64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem table_valid {a : Authority} {s : Cpu} (entry : Entry a s) : (tableLoan s).Valid := by
  have extent := entry.tableValid
  change (table s).toNat + slotCount * slotSize ≤ 2^64
  rw [table, BitVec.toNat_add]
  change ((s.mem.readSize .q (context s)).toNat + sessionsOffset) % 2^64 + slotCount * slotSize ≤ 2^64
  rw [Nat.mod_eq_of_lt (by unfold slotCount slotSize at extent; omega)]
  exact extent

theorem table_span {a : Authority} {s : Cpu} (entry : Entry a s) {index off width : Nat}
    (inside : index < slotCount) (fits : off + width ≤ slotSize) (i : Nat) (listed : i < width) :
    (tableLoan s).Contains (slotAddress (table s) index + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  unfold slotAddress
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply offset_in (table_valid entry)
  change index * slotSize + (off + i) < slotCount * slotSize
  unfold slotCount at *
  unfold slotSize at *
  omega

theorem field_valid {a : Authority} {s : Cpu} (entry : Entry a s) {index : Nat}
    (listed : index < slotCount) (ep : Bool) :
    (Region.mk (slotAddress (table s) index + fieldOffset ep) 32).Valid := by
  have extent := table_valid entry
  change (table s).toNat + slotCount * slotSize ≤ 2^64 at extent
  unfold slotCount at extent listed
  unfold slotSize at extent
  have atSlot : (slotAddress (table s) index).toNat = (table s).toNat + index * 112 := by
    unfold slotAddress slotSize
    have small : index * 112 < 2^64 := by omega
    have noWrap : (table s).toNat + index * 112 < 2^64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt noWrap]
  change (slotAddress (table s) index + fieldOffset ep).toNat + 32 ≤ 2^64
  rw [BitVec.toNat_add, atSlot]
  have field : (fieldOffset ep).toNat ≤ 32 := by cases ep <;> decide
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem Frame.context {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m) :
    m.readSize .q (context s) = s.mem.readSize .q (context s) := by
  apply read_word_unchanged
  intro i hi
  exact frame _ (fun stackHit => (entry.stackSeparate _ stackHit).2.2.1 (offset_in (context_valid entry) hi))

theorem Frame.marker {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m)
    {index : Nat} (present : index < slotCount) :
    m.readSize .q (slotAddress (table s) index + 64#64) = (slotData s index).marker := by
  unfold slotData
  apply read_word_unchanged
  intro j hj
  exact frame _ (fun stackHit => (entry.stackSeparate _ stackHit).2.2.2.2.1
    (table_span entry present (off := 64) (width := 8) (by decide) j hj))

theorem Frame.identifier {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m)
    {index : Nat} (present : index < slotCount) (i : Nat) (within : i < 32) :
    m.read (slotAddress (table s) index + 0#64 + BitVec.ofNat 64 i) = (slotData s index).identifier i := by
  unfold slotData
  apply frame
  intro stackHit
  exact (entry.stackSeparate _ stackHit).2.2.2.2.1
    (table_span entry present (off := 0) (by decide) i within)

theorem Frame.query {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m)
    (i : Nat) (within : i < 32) :
    m.read (needle s + BitVec.ofNat 64 i) = request s i := by
  unfold request
  apply frame
  intro stackHit
  exact (entry.stackSeparate _ stackHit).2.2.2.1 (offset_in entry.needleValid within)

theorem Frame.endpointByte {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m)
    {index : Nat} (present : index < slotCount) (i : Nat) (within : i < 32) :
    m.read (slotAddress (table s) index + 32#64 + BitVec.ofNat 64 i) = (slotData s index).endpoint i := by
  unfold slotData
  apply frame
  intro stackHit
  exact (entry.stackSeparate _ stackHit).2.2.2.2.1
    (table_span entry present (off := 32) (by decide) i within)

theorem Frame.endpointInput {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m)
    (i : Nat) (within : i < 32) :
    m.read (endpoint s + BitVec.ofNat 64 i) = endpointBytes s i := by
  unfold endpointBytes
  apply frame
  intro stackHit
  exact (entry.stackSeparate _ stackHit).2.2.2.2.2.2 (offset_in entry.endpointValid within)

theorem Frame.continuation {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m) :
    m.readSize .q s.regs.rsp = continuation s := by
  change m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp
  apply read_word_unchanged
  intro i hi
  exact frame _ (fun stackHit => (entry.stackSeparate _ stackHit).2.2.2.2.2.1 (offset_in entry.returnSlotValid hi))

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

end Discv5.SessionFind.X86_64
