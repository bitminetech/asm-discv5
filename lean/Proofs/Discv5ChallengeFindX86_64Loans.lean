import Proofs.Discv5ChallengeFindX86_64Stack

namespace Discv5.ChallengeFind.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in read_word_unchanged spillAddress writeN_outside read_write_word)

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
  change ((s.mem.readSize .q (context s)).toNat + challengesOffset) % 2^64 + slotCount * slotSize ≤ 2^64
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
  have atSlot : (slotAddress (table s) index).toNat = (table s).toNat + index * 136 := by
    unfold slotAddress slotSize
    have small : index * 136 < 2^64 := by omega
    have noWrap : (table s).toNat + index * 136 < 2^64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt noWrap]
  change (slotAddress (table s) index + fieldOffset ep).toNat + 32 ≤ 2^64
  rw [BitVec.toNat_add, atSlot]
  have field : (fieldOffset ep).toNat ≤ 32 := by cases ep <;> decide
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem table_offset_nat {a : Authority} {s : Cpu} (entry : Entry a s) {i off : Nat}
    (listed : i < slotCount) (within : off < slotSize) :
    (slotAddress (table s) i + BitVec.ofNat 64 off).toNat = (table s).toNat + i * slotSize + off := by
  have tableFits := table_valid entry
  change (table s).toNat + slotCount * slotSize ≤ 2^64 at tableFits
  unfold slotCount slotSize at *
  unfold slotAddress slotSize
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : i * 136 < 2^64), Nat.mod_eq_of_lt (by omega : off < 2^64),
    Nat.mod_eq_of_lt (by omega : (table s).toNat + i * 136 < 2^64),
    Nat.mod_eq_of_lt (by omega : (table s).toNat + i * 136 + off < 2^64)]

theorem sent_valid {a : Authority} {s : Cpu} (entry : Entry a s) {i : Nat} (listed : i < slotCount) :
    (sentLoan s i).Valid := by
  have valid := table_valid entry
  change (table s).toNat + slotCount * slotSize ≤ 2^64 at valid
  change (slotAddress (table s) i + BitVec.ofNat 64 64).toNat + 8 ≤ 2^64
  rw [table_offset_nat entry listed (by decide)]
  unfold slotCount slotSize at *
  omega

theorem sent_inside_table {a : Authority} {s : Cpu} (entry : Entry a s) {i : Nat} (listed : i < slotCount)
    {a : Address} (inside : (sentLoan s i).Contains a) : (tableLoan s).Contains a := by
  change (slotAddress (table s) i + BitVec.ofNat 64 64).toNat ≤ a.toNat ∧
    a.toNat < (slotAddress (table s) i + BitVec.ofNat 64 64).toNat + 8 at inside
  rw [table_offset_nat entry listed (by decide)] at inside
  change (table s).toNat ≤ a.toNat ∧ a.toNat < (table s).toNat + slotCount * slotSize
  unfold slotCount slotSize at *
  omega

theorem sent_disjoint {a : Authority} {s : Cpu} (entry : Entry a s) {i j : Nat}
    (listed : i < slotCount) (other : j < slotCount) (different : i ≠ j) :
    (sentLoan s i).Disjoint (sentLoan s j) := by
  intro address ha hb
  change (slotAddress (table s) i + BitVec.ofNat 64 64).toNat ≤ address.toNat ∧
    address.toNat < (slotAddress (table s) i + BitVec.ofNat 64 64).toNat + 8 at ha
  change (slotAddress (table s) j + BitVec.ofNat 64 64).toNat ≤ address.toNat ∧
    address.toNat < (slotAddress (table s) j + BitVec.ofNat 64 64).toNat + 8 at hb
  rw [table_offset_nat entry listed (by decide)] at ha
  rw [table_offset_nat entry other (by decide)] at hb
  unfold slotSize at *
  omega

theorem sent_avoids_fields {a : Authority} {s : Cpu} (entry : Entry a s) {i j off : Nat}
    (listed : i < slotCount) (other : j < slotCount) (field : off < 64) :
    ¬ (sentLoan s i).Contains (slotAddress (table s) j + BitVec.ofNat 64 off) := by
  intro inside
  change (slotAddress (table s) i + BitVec.ofNat 64 64).toNat ≤
      (slotAddress (table s) j + BitVec.ofNat 64 off).toNat ∧
    (slotAddress (table s) j + BitVec.ofNat 64 off).toNat <
      (slotAddress (table s) i + BitVec.ofNat 64 64).toNat + 8 at inside
  rw [table_offset_nat entry listed (by decide), table_offset_nat entry other (by unfold slotSize; omega)] at inside
  unfold slotSize at *
  omega

theorem clock_valid {a : Authority} {s : Cpu} (entry : Entry a s) : (clockLoan s).Valid := by
  have h := entry.contextValid
  change (clockAddress s).toNat + 8 ≤ 2^64
  rw [clockAddress, BitVec.toNat_add]
  change (s.regs.rdi.toNat + 24) % 2^64 + 8 ≤ 2^64
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem call_slot_valid {a : Authority} {s : Cpu} (entry : Entry a s) :
    (Region.mk (spillAddress s 10) 8).Valid := by
  change (spillAddress s 10).toNat + 8 ≤ 2^64
  rw [slot_nat entry (by decide)]
  have enough := entry.stackLower
  have top := s.regs.rsp.isLt
  omega

theorem call_slot_aligned {a : Authority} {s : Cpu} (entry : Entry a s) :
    (spillAddress s 10).toNat % 16 = 8 := by
  rw [slot_nat entry (by decide)]
  have enough := entry.stackLower
  have aligned := entry.stackAligned
  omega

theorem Frame.context {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m) :
    m.readSize .q (context s) = s.mem.readSize .q (context s) := by
  apply read_word_unchanged
  intro i hi
  apply frame
  have inside := offset_in (context_valid entry) hi
  rintro (inStack | ⟨j, hj, sent⟩)
  · exact (entry.stackSeparate _ inStack).2.2.1 inside
  · exact (entry.sentSeparate j hj _ sent).2.2.1 inside

theorem Frame.clock {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m) :
    m.readSize .q (clockAddress s) = X86_64.clock s := by
  apply read_word_unchanged
  intro i hi
  apply frame
  have inside := offset_in (clock_valid entry) hi
  rintro (inStack | ⟨j, hj, sent⟩)
  · exact (entry.stackSeparate _ inStack).2.2.2.2.2.2.2 inside
  · exact (entry.sentSeparate j hj _ sent).2.2.2.2.2.1 inside

theorem Frame.field {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m)
    {index offset : Nat} (present : index < slotCount) (within : offset < 64) :
    m.read (slotAddress (table s) index + BitVec.ofNat 64 offset) =
      s.mem.read (slotAddress (table s) index + BitVec.ofNat 64 offset) := by
  apply frame
  rintro (inStack | ⟨j, hj, sent⟩)
  · have allowed := table_span entry present (off := offset) (width := 1) (by unfold slotSize; omega) 0 (by decide)
    exact (entry.stackSeparate _ inStack).2.2.2.2.1 (by simpa using allowed)
  · exact sent_avoids_fields entry hj present within sent

theorem Frame.identifier {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m)
    {index : Nat} (present : index < slotCount) (i : Nat) (within : i < 32) :
    m.read (slotAddress (table s) index + 0#64 + BitVec.ofNat 64 i) = (slotData s index).identifier i := by
  simpa only [slotData, BitVec.add_zero] using frame.field entry present (show i < 64 by omega)

theorem Frame.endpointByte {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m)
    {index : Nat} (present : index < slotCount) (i : Nat) (within : i < 32) :
    m.read (slotAddress (table s) index + 32#64 + BitVec.ofNat 64 i) = (slotData s index).endpoint i := by
  have h := frame.field entry present (show 32 + i < 64 by omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc] at h
  exact h

theorem Frame.query {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m)
    (i : Nat) (within : i < 32) :
    m.read (needle s + BitVec.ofNat 64 i) = request s i := by
  apply frame
  have inside := offset_in entry.needleValid within
  rintro (inStack | ⟨j, hj, sent⟩)
  · exact (entry.stackSeparate _ inStack).2.2.2.1 inside
  · exact (entry.sentSeparate j hj _ sent).2.2.2.1 inside

theorem Frame.endpointInput {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m)
    (i : Nat) (within : i < 32) :
    m.read (endpoint s + BitVec.ofNat 64 i) = endpointBytes s i := by
  apply frame
  have inside := offset_in entry.endpointValid within
  rintro (inStack | ⟨j, hj, sent⟩)
  · exact (entry.stackSeparate _ inStack).2.2.2.2.2.2.1 inside
  · exact (entry.sentSeparate j hj _ sent).2.2.2.2.1 inside

theorem Frame.continuation {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m) :
    m.readSize .q s.regs.rsp = X86_64.continuation s := by
  apply read_word_unchanged
  intro i hi
  apply frame
  have inside := offset_in entry.returnSlotValid hi
  rintro (inStack | ⟨j, hj, sent⟩)
  · exact (entry.stackSeparate _ inStack).2.2.2.2.2.1 inside
  · exact (entry.sentSeparate j hj _ sent).2.2.2.2.2.2 inside

theorem sent_not_stack {a : Authority} {s : Cpu} (entry : Entry a s) {i : Nat} (listed : i < slotCount)
    {p : Address} (inside : (sentLoan s i).Contains p) :
    ¬(stack s).Contains p :=
  fun stack => (entry.stackSeparate _ stack).2.2.2.2.1 (sent_inside_table entry listed inside)

theorem clear_byte {a : Authority} {s : Cpu} (entry : Entry a s) {m : Mem} {i : Nat} (listed : i < slotCount)
    {p : Address} (outside : ¬(sentLoan s i).Contains p) :
    (clearSent s m i).read p = m.read p := by
  apply writeN_outside
  intro j hj eq
  exact outside (eq ▸ offset_in (sent_valid entry listed) hj)

theorem StackFrame.clear {a : Authority} {s : Cpu} (entry : Entry a s) {m : Mem}
    (frame : StackFrame s m) {i : Nat} (listed : i < slotCount) :
    StackFrame s (clearSent s m i) := by
  refine ⟨?_, ?_⟩
  · intro p outside
    exact (clear_byte entry listed (fun hit => outside (.inr ⟨i, listed, hit⟩))).trans (frame.outside p outside)
  · intro j hj
    have read : (clearSent s m i).readSize .q (spillAddress s (j + 1)) = m.readSize .q (spillAddress s (j + 1)) := by
      apply read_word_unchanged
      intro k hk
      exact clear_byte entry listed (fun hit => sent_not_stack entry listed hit
        (slot_inside entry (by omega) (by omega) hk))
    exact read.trans (frame.saved j hj)

theorem clear_read_sent {a : Authority} {s : Cpu} (entry : Entry a s) {m : Mem} {i j : Nat}
    (written : i < slotCount) (read : j < slotCount) :
    (clearSent s m i).readSize .q (sentAddress s j) = if j = i then 0#64 else m.readSize .q (sentAddress s j) := by
  by_cases eq : j = i
  · subst j
    rw [if_pos rfl]
    exact read_write_word m _ _
  · rw [if_neg eq]
    apply read_word_unchanged
    intro k hk
    apply clear_byte entry written
    intro inside
    exact sent_disjoint entry written read (Ne.symm eq) _ inside (offset_in (sent_valid entry read) hk)

theorem clear_read_stack {a : Authority} {s : Cpu} (entry : Entry a s) {m : Mem} {i n : Nat}
    (written : i < slotCount) (lo : 0 < n) (hi : n ≤ 10) :
    (clearSent s m i).readSize .q (spillAddress s n) = m.readSize .q (spillAddress s n) := by
  apply read_word_unchanged
  intro k hk
  exact clear_byte entry written (fun hit => sent_not_stack entry written hit (slot_inside entry lo hi hk))

theorem stack_write_sent {a : Authority} {s : Cpu} (entry : Entry a s) (m : Mem) {i n : Nat} (value : Address)
    (listed : i < slotCount) (lo : 0 < n) (hi : n ≤ 10) :
    (m.writeSize .q (spillAddress s n) value).readSize .q (sentAddress s i) = m.readSize .q (sentAddress s i) := by
  apply read_word_unchanged
  intro k hk
  apply writeN_outside
  intro j hj eq
  exact sent_not_stack entry listed (offset_in (sent_valid entry listed) hk) (eq.symm ▸ slot_inside entry lo hi hj)

theorem pushes_preserve_sent {a : Authority} {s : Cpu} (entry : Entry a s) (n : Nat) (fit : n ≤ 6)
    {i : Nat} (listed : i < slotCount) :
    (afterPush s n).mem.readSize .q (sentAddress s i) = (slotData s i).sent := by
  apply read_word_unchanged
  intro k hk
  exact spills_outside entry n fit (sent_not_stack entry listed (offset_in (sent_valid entry listed) hk))

end Discv5.ChallengeFind.X86_64
