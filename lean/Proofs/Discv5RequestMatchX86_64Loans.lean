import Proofs.Discv5RequestMatchX86_64Stack

namespace Discv5.RequestMatch.X86_64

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
  change ((s.mem.readSize .q (context s)).toNat + requestsOffset) % 2^64 + slotCount * slotSize ≤ 2^64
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

def compareAddress (s : Cpu) (index : Nat) (ep : Bool) : Address :=
  slotAddress (table s) index + (if ep then 72#64 else 0#64)

def compareQuery (s : Cpu) (ep : Bool) : Address :=
  if ep then endpoint s else nodeId s

def comparedBytes (s : Cpu) (index : Nat) (ep : Bool) : Nat → BitVec 8 :=
  if ep then (slotData s index).endpoint else (slotData s index).nodeId

def queryBytes (s : Cpu) (ep : Bool) : Nat → BitVec 8 :=
  if ep then (query s).endpoint else (query s).nodeId

theorem compare_valid {a : Authority} {s : Cpu} (entry : Entry a s) {index : Nat}
    (listed : index < slotCount) (ep : Bool) :
    (Region.mk (compareAddress s index ep) 32).Valid := by
  have extent := table_valid entry
  change (table s).toNat + slotCount * slotSize ≤ 2^64 at extent
  unfold slotCount at extent listed
  unfold slotSize at extent
  have slotNat : (slotAddress (table s) index).toNat = (table s).toNat + index * 152 := by
    unfold slotAddress slotSize
    have h : index * 152 < 2^64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
    exact Nat.mod_eq_of_lt (by omega)
  cases ep
  · change (slotAddress (table s) index + 0#64).toNat + 32 ≤ 2^64
    rw [BitVec.add_zero, slotNat]
    omega
  · change (slotAddress (table s) index + 72#64).toNat + 32 ≤ 2^64
    rw [BitVec.toNat_add, slotNat]
    change ((table s).toNat + index * 152 + 72) % 2^64 + 32 ≤ 2^64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem endpoint_valid {a : Authority} {s : Cpu} (entry : Entry a s) : (endpointLoan s).Valid := by
  have extent := entry.endpointValid
  change (s.regs.rdi + 32#64).toNat + 32 ≤ 2^64
  rw [BitVec.toNat_add]
  change (s.regs.rdi.toNat + 32) % 2^64 + 32 ≤ 2^64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem compare_loan {a : Authority} {s : Cpu} (entry : Entry a s) {index : Nat} (listed : index < slotCount)
    (ep : Bool) (j : Nat) (hj : j < 32) :
    (tableLoan s).Contains (compareAddress s index ep + BitVec.ofNat 64 j) := by
  cases ep
  · exact table_span entry listed (off := 0) (width := 32) (by decide) j hj
  · exact table_span entry listed (off := 72) (width := 32) (by decide) j hj

theorem Frame.context {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m) :
    m.readSize .q (context s) = s.mem.readSize .q (context s) := by
  apply read_word_unchanged
  intro i hi
  exact frame _ (fun stackHit => (entry.stackSeparate _ stackHit).2.2.1 (offset_in (context_valid entry) hi))

theorem Frame.tableByte {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m)
    {index off : Nat} (present : index < slotCount) (fits : off < slotSize) :
    m.read (slotAddress (table s) index + BitVec.ofNat 64 off) =
      s.mem.read (slotAddress (table s) index + BitVec.ofNat 64 off) := by
  apply frame
  intro stackHit
  have inTable := table_span entry present (off := off) (width := 1) (by omega) 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at inTable
  exact (entry.stackSeparate _ stackHit).2.2.2.2.2.1 inTable

theorem Frame.tableWord {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m)
    {index off : Nat} (present : index < slotCount) (fits : off + 8 ≤ slotSize) :
    m.readSize .q (slotAddress (table s) index + BitVec.ofNat 64 off) =
      s.mem.readSize .q (slotAddress (table s) index + BitVec.ofNat 64 off) := by
  apply read_word_unchanged
  intro j hj
  exact frame _ (fun hit => (entry.stackSeparate _ hit).2.2.2.2.2.1 (table_span entry present fits j hj))

theorem Frame.compare {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m)
    {index : Nat} (present : index < slotCount) (ep : Bool) (i : Nat) (within : i < 32) :
    m.read (compareAddress s index ep + BitVec.ofNat 64 i) = comparedBytes s index ep i := by
  have h := frame _ (fun stackHit => (entry.stackSeparate _ stackHit).2.2.2.2.2.1 (compare_loan entry present ep i within))
  cases ep
  · change m.read (slotAddress (table s) index + 0#64 + BitVec.ofNat 64 i) = _
    change m.read (slotAddress (table s) index + 0#64 + BitVec.ofNat 64 i) =
      s.mem.read (slotAddress (table s) index + 0#64 + BitVec.ofNat 64 i) at h
    rw [BitVec.add_zero] at h ⊢
    exact h
  · exact h

theorem Frame.query {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m)
    (ep : Bool) (i : Nat) (within : i < 32) :
    m.read (compareQuery s ep + BitVec.ofNat 64 i) = queryBytes s ep i := by
  cases ep
  · exact frame _ (fun hit => (entry.stackSeparate _ hit).2.2.2.1 (offset_in entry.idValid within))
  · exact frame _ (fun hit => (entry.stackSeparate _ hit).2.2.2.2.1 (offset_in (endpoint_valid entry) within))

theorem Frame.continuation {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m) :
    m.readSize .q s.regs.rsp = continuation s := by
  change m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp
  apply read_word_unchanged
  intro i hi
  exact frame _ (fun stackHit => (entry.stackSeparate _ stackHit).2.2.2.2.2.2 (offset_in entry.returnSlotValid hi))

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

end Discv5.RequestMatch.X86_64
