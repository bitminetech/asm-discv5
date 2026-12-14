import ImportedProofs.Discv5ENRDecode.ARM64PairOutputFrame

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Rlp.Reference
open Discv5.Zero.ARM64 (Within)
open Discv5.Copy.ARM64 (readBytes readBytes_outside read_written)
open Discv5.ENREndpoint.ARM64 (write32_bytes word32Bytes slice_inside)

set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private theorem readWord32_written (m : Memory) (p : BitVec 64) (value : BitVec 32) :
    readBytes (m.write32 p value) p 4 = word32Bytes value := by
  rw [write32_bytes]
  exact read_written m p (word32Bytes value) (by change 4 ≤ 2 ^ 64; decide)

private theorem readWord32_keep (m : Memory) (p : BitVec 64) (readOffset writeOffset : Nat) (value : BitVec 32)
    (readFit : readOffset + 4 ≤ 2 ^ 64) (writeFit : writeOffset + 4 ≤ 2 ^ 64)
    (apart : readOffset + 4 ≤ writeOffset ∨ writeOffset + 4 ≤ readOffset) :
    readBytes (m.write32 (p + BitVec.ofNat 64 writeOffset) value) (p + BitVec.ofNat 64 readOffset) 4 =
      readBytes m (p + BitVec.ofNat 64 readOffset) 4 := by
  rw [write32_bytes]
  apply readBytes_outside
  intro a read write
  rcases apart with before | after
  · exact differentSlices before writeFit read write
  · exact differentSlices after readFit write read

def PairSpanWords (m : Memory) (p : BitVec 64) (key keyLength val valLength kind : BitVec 32) : Prop :=
  readBytes m p 4 = word32Bytes key ∧
  readBytes m (p + 4#64) 4 = word32Bytes keyLength ∧
  readBytes m (p + 8#64) 4 = word32Bytes val ∧
  readBytes m (p + 12#64) 4 = word32Bytes valLength ∧
  readBytes m (p + 16#64) 4 = word32Bytes kind

theorem pairSlotMemory_words (base : BitVec 64) (s : State) :
    PairSpanWords (pairSlotMemory base s) (s.readReg64 .x17)
      ((s.readReg64 .x14 - s.readReg64 .x22).truncate 32) ((s.readReg64 .x15).truncate 32)
      ((pairSpanOffset s).truncate 32) ((pairSpanWidth s).truncate 32)
      ((s.mem.read64 (s.readReg64 .x12)).truncate 32) := by
  let p := s.readReg64 .x17
  let key := (s.readReg64 .x14 - s.readReg64 .x22).truncate 32
  let keyLength := (s.readReg64 .x15).truncate 32
  let val := (pairSpanOffset s).truncate 32
  let valLength := (pairSpanWidth s).truncate 32
  let kind := (s.mem.read64 (s.readReg64 .x12)).truncate 32
  let a := s.mem.write32 p key
  let b := a.write32 (p + BitVec.ofNat 64 4) keyLength
  let c := b.write32 (p + BitVec.ofNat 64 16) kind
  let d := c.write32 (p + BitVec.ofNat 64 8) val
  let e := d.write32 (p + BitVec.ofNat 64 12) valLength
  change PairSpanWords e p key keyLength val valLength kind
  refine ⟨?_, ?_, ?_, readWord32_written d _ valLength, ?_⟩
  · rw [← BitVec.add_zero p]
    dsimp only [e, d, c, b]
    rw [readWord32_keep _ p 0 12 _ (by decide) (by decide) (by decide),
      readWord32_keep _ p 0 8 _ (by decide) (by decide) (by decide),
      readWord32_keep _ p 0 16 _ (by decide) (by decide) (by decide),
      readWord32_keep _ p 0 4 _ (by decide) (by decide) (by decide)]
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using readWord32_written s.mem p key
  · change readBytes e (p + BitVec.ofNat 64 4) 4 = _
    dsimp only [e, d, c]
    rw [readWord32_keep _ p 4 12 _ (by decide) (by decide) (by decide),
      readWord32_keep _ p 4 8 _ (by decide) (by decide) (by decide),
      readWord32_keep _ p 4 16 _ (by decide) (by decide) (by decide)]
    exact readWord32_written a _ keyLength
  · change readBytes e (p + BitVec.ofNat 64 8) 4 = _
    dsimp only [e]
    rw [readWord32_keep _ p 8 12 _ (by decide) (by decide) (by decide)]
    exact readWord32_written c _ val
  · change readBytes e (p + BitVec.ofNat 64 16) 4 = _
    dsimp only [e, d]
    rw [readWord32_keep _ p 16 12 _ (by decide) (by decide) (by decide),
      readWord32_keep _ p 16 8 _ (by decide) (by decide) (by decide)]
    exact readWord32_written b _ kind

theorem readBytes_fromCells {m n : Memory} {p : BitVec 64} {width : Nat}
    (cells : ∀ i < width, m.cells (p + BitVec.ofNat 64 i) = n.cells (p + BitVec.ofNat 64 i)) :
    readBytes m p width = readBytes n p width := by
  induction width generalizing p with
  | zero => rfl
  | succ width ih =>
    have head : m.cells p = n.cells p := by simpa using cells 0 (by omega)
    simp only [readBytes, Memory.read8, head]
    congr 1
    apply ih
    exact Discv5.ENREndpoint.ARM64.cells_tail cells

theorem PairSpanWords.transfer {m n : Memory} {p : BitVec 64} {a b c d e : BitVec 32}
    (words : PairSpanWords m p a b c d e)
    (cells : ∀ q, Within p 20 q → n.cells q = m.cells q) : PairSpanWords n p a b c d e := by
  have same (off : Nat) (fits : off + 4 ≤ 20) :
      readBytes n (p + BitVec.ofNat 64 off) 4 = readBytes m (p + BitVec.ofNat 64 off) 4 := by
    apply readBytes_fromCells
    intro i small
    exact cells _ (slice_inside fits ⟨i, small, rfl⟩)
  have first : readBytes n p 4 = readBytes m p 4 := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using same 0 (by decide)
  exact ⟨first.trans words.1,
    (same 4 (by decide)).trans words.2.1, (same 8 (by decide)).trans words.2.2.1,
    (same 12 (by decide)).trans words.2.2.2.1, (same 16 (by decide)).trans words.2.2.2.2⟩

theorem pairContinuedMemory_words {base : BitVec 64} {s : State}
    (apart : ∀ q, Within (s.readReg64 .x17) 20 q → ¬ Within (s.readReg64 .x21) 136 q) :
    PairSpanWords (pairContinuedMemory base s) (s.readReg64 .x17)
      ((s.readReg64 .x14 - s.readReg64 .x22).truncate 32) ((s.readReg64 .x15).truncate 32)
      ((pairSpanOffset s).truncate 32) ((pairSpanWidth s).truncate 32)
      ((s.mem.read64 (s.readReg64 .x12)).truncate 32) := by
  unfold pairContinuedMemory
  split
  · apply (pairSlotMemory_words base s).transfer
    exact fun q hit => (stringFieldFrame (pairDispatchState base s)).1 q (apart q hit)
  · exact pairSlotMemory_words base s

def rowValueFields (value : Record) : BitVec 64 × BitVec 64 × BitVec 64 :=
  let offset := BitVec.ofNat 64 value.offset
  let width := BitVec.ofNat 64 value.length
  let header := BitVec.ofNat 64 (listHeaderSize width)
  if value.kind = .bytes then (offset, width, 1#64) else (offset - header, width + header, 2#64)

def pairRowWords (m : Memory) (p : BitVec 64) (key value : Record) : Prop :=
  let (offset, width, kind) := rowValueFields value
  PairSpanWords m p (BitVec.ofNat 32 key.offset) (BitVec.ofNat 32 key.length) (offset.truncate 32)
    (width.truncate 32) (kind.truncate 32)

theorem pairAdvanceOutput_words {base target encoded table out stack off wire rows s prepared t}
    (loan : PairLoan base target encoded table out stack)
    (inv : PairInvariant base target encoded table out stack off wire rows s)
    (within : RowsWithin wire rows) (advanced : PairCursorAdvanced base s prepared t) :
    let i := (s.readReg64 .x25).toNat
    pairRowWords t.mem (out.base + BitVec.ofNat 64 (pairSlotOffset s)) (recordAt rows i) (recordAt rows (i + 1)) := by
  obtain ⟨active, _, present, setup, result, _⟩ := advanced
  let i := (s.readReg64 .x25).toNat
  have rowCount : rows.size < 2 ^ 64 := inv.memory.items.1.2.2.2.2.2.1
  rw [inv.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt rowCount] at active
  have next := pairValueIndex_ofTable inv.memory.items inv.count active present
  have key := pairKeyWire_ofTable inv.memory.input inv.memory.items inv.memory.tableRead inv.atTable within active
  have keyOffset : prepared.readReg64 .x14 - prepared.readReg64 .x22 = BitVec.ofNat 64 rows[i].offset := by
    rw [setup.key, key.2.1, setup.regs 22#5 (by decide) (by decide)]
    change s.readReg64 .x22 + BitVec.ofNat 64 rows[i].offset - s.readReg64 .x22 = _
    rw [BitVec.add_comm, BitVec.add_sub_cancel]
  have keyWidth : prepared.readReg64 .x15 = BitVec.ofNat 64 rows[i].length := by
    simpa only [setup.width, BitVec.ofNat_toNat, BitVec.setWidth_eq] using
      congrArg (BitVec.ofNat 64) key.2.2
  have save : PairMemoryEffect out stack s.mem prepared.mem := by
    rw [setup.memory, inv.sp]
    exact PairMemoryEffect.saveWidth
  have memory := pairMemory_after loan inv.memory save
  have tableAt : prepared.readReg64 .x23 = table.base + 24 :=
    (setup.regs 23#5 (by decide) (by decide)).trans inv.atTable
  have cursor : prepared.readReg64 .x25 = s.readReg64 .x25 :=
    setup.regs 25#5 (by decide) (by decide)
  have address : prepared.readReg64 .x12 = pairNextValueRow prepared := by
    rw [setup.row, pairNextValueRow, pairNextValueRow, pairNextValueIndex, pairNextValueIndex, cursor,
      setup.regs 23#5 (by decide) (by decide)]
  have nextRow := nextPairTableRow memory.items memory.tableRead tableAt (by rw [cursor]; exact next)
  rw [← address] at nextRow
  have valRow : PairTableRow prepared.mem (prepared.readReg64 .x12) rows[i + 1] := by
    simpa only [cursor] using nextRow
  have slotAt : prepared.readReg64 .x17 = out.base + BitVec.ofNat 64 (pairSlotOffset s) := by
    rw [setup.output, pairOutputAddress_eq, inv.output]
  have outputAt : prepared.readReg64 .x21 = out.base :=
    (setup.regs 21#5 (by decide) (by decide)).trans inv.output
  have offsetBound := pairSlotOffset_fits present
  have afterPrefix : ∀ q, Within (prepared.readReg64 .x17) 20 q → ¬ Within (prepared.readReg64 .x21) 136 q := by
    intro q atSlot before
    rw [slotAt] at atSlot
    rw [outputAt, ← BitVec.add_zero out.base] at before
    exact differentSlices (a := 0) (by unfold pairSlotOffset; omega) (by omega) before atSlot
  have words := pairContinuedMemory_words (base := base) afterPrefix
  rw [← result.memory, slotAt, keyOffset, keyWidth, valRow.kind] at words
  have slotOffset : pairSpanOffset prepared =
      if rows[i + 1].kind = .bytes then BitVec.ofNat 64 rows[i + 1].offset
        else BitVec.ofNat 64 rows[i + 1].offset - BitVec.ofNat 64 (listHeaderSize (BitVec.ofNat 64 rows[i + 1].length)) := by
    rw [pairSpanOffset, valRow.kind, valRow.offset, valRow.length]
    split <;> simp_all only [BitVec.reduceEq, if_true, if_false]
  have slotWidth : pairSpanWidth prepared =
      if rows[i + 1].kind = .bytes then BitVec.ofNat 64 rows[i + 1].length
        else BitVec.ofNat 64 rows[i + 1].length + BitVec.ofNat 64 (listHeaderSize (BitVec.ofNat 64 rows[i + 1].length)) := by
    rw [pairSpanWidth, valRow.kind, valRow.length]
    split <;> simp_all only [BitVec.reduceEq, if_true, if_false]
  rw [slotOffset, slotWidth] at words
  simp only [recordAt, Array.getElem?_eq_getElem active, Array.getElem?_eq_getElem next, Option.getD_some]
  change pairRowWords t.mem (out.base + BitVec.ofNat 64 (pairSlotOffset s)) rows[i] rows[i + 1]
  by_cases kind : rows[i + 1].kind = .bytes
  · simp only [kind, if_true, pairRowWords, rowValueFields] at words ⊢
    simpa only [BitVec.truncate_eq_setWidth, BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)] using words
  · simp only [kind, if_false, pairRowWords, rowValueFields] at words ⊢
    simpa only [BitVec.truncate_eq_setWidth, BitVec.setWidth_ofNat_of_le (by decide : 32 ≤ 64)] using words

end Discv5.ENRDecode.ARM64
