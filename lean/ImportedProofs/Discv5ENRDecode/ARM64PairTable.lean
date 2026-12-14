import ImportedProofs.Discv5ENRDecode.ARM64TableRoot
import ImportedProofs.Discv5ENRDecode.ARM64PairAdvance
import ImportedProofs.Discv5ENRDecode.ARM64PairKey

namespace Discv5.ENRDecode.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_read caller_region_contains_offset)
open Rlp.Layout Rlp.Reference

def pairTableAddress (items : Region) (i : Nat) : BitVec 64 :=
  items.base + BitVec.ofNat 64 (24 + 32 * i)

structure PairTableRow (m : Memory) (address : BitVec 64) (row : Record) : Prop where
  kind : m.read64 address = if row.kind = .bytes then 1 else 2
  offset : m.read64 (address + 8) = BitVec.ofNat 64 row.offset
  length : m.read64 (address + 16) = BitVec.ofNat 64 row.length
  items : m.read64 (address + 24) = BitVec.ofNat 64 row.items
  readable : ∀ lane : Fin 4, m.canRead (address + BitVec.ofNat 64 (8 * lane.val)) 8 = true

theorem pairTableAddress_lane (items : Region) (i n : Nat) :
    pairTableAddress items i + BitVec.ofNat 64 n =
      items.base + BitVec.ofNat 64 (24 + 32 * i + n) := by
  rw [pairTableAddress, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem pairTableRow {m : Memory} {items : Region} {rows : Array Record}
    (layout : ItemsAt m.read8 items 24 rows)
    (grants : PublishedTable m items rows)
    {i : Nat} (index : i < rows.size) :
    PairTableRow m (pairTableAddress items i) rows[i] := by
  obtain ⟨kind, offset, length, count⟩ := layout.2 ⟨i, index⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [pairTableAddress, Rlp.Layout.read_word_at kind]
    cases rows[i].kind <;> rfl
  · change m.read64 (pairTableAddress items i + BitVec.ofNat 64 8) = BitVec.ofNat 64 rows[i].offset
    rw [pairTableAddress_lane]
    exact Rlp.Layout.read_word_at offset
  · change m.read64 (pairTableAddress items i + BitVec.ofNat 64 16) = BitVec.ofNat 64 rows[i].length
    rw [pairTableAddress_lane]
    exact Rlp.Layout.read_word_at length
  · change m.read64 (pairTableAddress items i + BitVec.ofNat 64 24) = BitVec.ofNat 64 rows[i].items
    rw [pairTableAddress_lane]
    exact Rlp.Layout.read_word_at count
  · intro lane
    rw [pairTableAddress_lane]
    have limit := lane.isLt
    exact published_table_read layout grants _ 8 (by omega)

private theorem shiftIndex (i : BitVec 64) :
    i <<< 5 = BitVec.ofNat 64 (32 * i.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
  simp [Nat.shiftLeft_eq, Nat.mul_comm]

theorem currentPairTableRow {s : State} {items : Region} {rows : Array Record}
    (layout : ItemsAt s.mem.read8 items 24 rows)
    (grants : PublishedTable s.mem items rows)
    (table : s.readReg64 .x23 = items.base + 24)
    (index : (s.readReg64 .x25).toNat < rows.size) :
    PairTableRow s.mem (pairKeyRow s) rows[(s.readReg64 .x25).toNat] := by
  rw [pairKeyRow, table, shiftIndex]
  simpa only [pairTableAddress, BitVec.ofNat_add, ← BitVec.add_assoc] using pairTableRow layout grants index

theorem pairNextValueRow_eq {s : State} {items : Region} {rows : Array Record}
    (layout : ItemsAt s.mem.read8 items 24 rows)
    (table : s.readReg64 .x23 = items.base + 24)
    (index : (s.readReg64 .x25).toNat + 1 < rows.size) :
    pairNextValueRow s = pairTableAddress items ((s.readReg64 .x25).toNat + 1) := by
  have bound := layout.1.2.2.2.2.2.1
  have next : (pairNextValueIndex s).toNat = (s.readReg64 .x25).toNat + 1 := by
    rw [pairNextValueIndex, BitVec.toNat_add]
    exact Nat.mod_eq_of_lt (Nat.lt_trans index bound)
  rw [pairNextValueRow, table, shiftIndex, next, pairTableAddress, BitVec.ofNat_add, BitVec.add_assoc]
  rfl

theorem nextPairTableRow {s : State} {items : Region} {rows : Array Record}
    (layout : ItemsAt s.mem.read8 items 24 rows)
    (grants : PublishedTable s.mem items rows)
    (table : s.readReg64 .x23 = items.base + 24)
    (index : (s.readReg64 .x25).toNat + 1 < rows.size) :
    PairTableRow s.mem (pairNextValueRow s) rows[(s.readReg64 .x25).toNat + 1] := by
  rw [pairNextValueRow_eq layout table index]
  exact pairTableRow layout grants index

theorem pairTable_congr {m n : Memory} {items : Region} {rows : Array Record}
    (layout : ItemsAt m.read8 items 24 rows)
    (keep : ∀ a, items.Contains a → n.read8 a = m.read8 a) :
    ItemsAt n.read8 items 24 rows := by
  obtain ⟨⟨⟨valid, align, extent, size⟩, lower, aligned, fit, start, count⟩, entries⟩ := layout
  have word {off value : Nat} (atWord : WordAt m.read8 items.base off value)
      (inside : off + 8 ≤ items.bytes) : WordAt n.read8 items.base off value := by
    refine ⟨atWord.1, fun i => ?_⟩
    have lane := i.isLt
    rw [keep _ (caller_region_contains_offset _ valid (off + i.val) (by omega))]
    exact atWord.2 i
  refine ⟨⟨⟨valid, align, extent, word size (by omega)⟩, lower, aligned, fit,
    word start (by omega), word count (by omega)⟩, ?_⟩
  intro i
  have bound := i.isLt
  obtain ⟨kind, offset, length, subtree⟩ := entries i
  exact ⟨word kind (by omega), word offset (by omega), word length (by omega), word subtree (by omega)⟩

end Discv5.ENRDecode.ARM64
