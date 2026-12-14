import ImportedProofs.Discv5ENRDecode.ARM64PairTable
import ImportedProofs.Discv5ENRDecode.ARM64PairSelect
import ImportedProofs.Discv5ENRDecode.PairRowBounds

namespace Discv5.ENRDecode.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_read)
open Rlp.Layout Rlp.Reference

theorem EncodedAt.intervalRead {m encoded off bytes} (layout : EncodedAt m encoded off bytes)
    (grants : ∀ addr, encoded.Contains addr → m.canRead addr 1 = true)
    {start n : Nat} (inside : start + n ≤ bytes.size) :
    m.canRead (encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 start) n = true := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_read m encoded layout.sized.1 grants (off + start) n (by
    have := layout.fits
    omega)

private theorem EncodedAt.rowWidth {m encoded off bytes} (layout : EncodedAt m encoded off bytes)
    {row : Record} (inside : row.offset + row.length ≤ bytes.size) :
    (BitVec.ofNat 64 row.length).toNat = row.length := by
  have count : bytes.size < 2 ^ 64 := layout.countWord.1
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by omega)

structure PreviousWireKey (s : State) (payload : BitVec 64) (wireSize : Nat) : Prop where
  saved : s.readReg64 .x26 ≠ 0#64 → ∃ start n : Nat, start + n ≤ wireSize ∧
    s.readReg64 .x26 = payload + BitVec.ofNat 64 start ∧
    (s.mem.read64 (s.sp + 96)).toNat = n

theorem pairKeyWire_ofTable {s : State} {encoded table : Region} {off : Nat}
    {wire : ByteArray} {rows : Array Record}
    (input : EncodedAt s.mem encoded off wire)
    (items : ItemsAt s.mem.read8 table 24 rows)
    (tableGrants : PublishedTable s.mem table rows)
    (tableBase : s.readReg64 .x23 = table.base + 24)
    (within : RowsWithin wire rows)
    (index : (s.readReg64 .x25).toNat < rows.size) :
    let row := rows[(s.readReg64 .x25).toNat]
    row.offset + row.length ≤ wire.size ∧
      pairKeyAddress s = s.readReg64 .x22 + BitVec.ofNat 64 row.offset ∧
      (pairKeyWidth s).toNat = row.length := by
  dsimp only
  have row := currentPairTableRow items tableGrants tableBase index
  have fit := within (s.readReg64 .x25).toNat index
  rw [recordAt, Array.getElem?_eq_getElem index] at fit
  refine ⟨fit, congrArg _ row.offset, ?_⟩
  unfold pairKeyWidth
  rw [row.length]
  exact input.rowWidth fit

theorem pairKeyAccess_ofTable {s : State} {encoded table : Region} {off : Nat}
    {wire : ByteArray} {rows : Array Record}
    (input : EncodedAt s.mem encoded off wire)
    (items : ItemsAt s.mem.read8 table 24 rows)
    (grants : ∀ x, encoded.Contains x → s.mem.canRead x 1 = true)
    (tableGrants : PublishedTable s.mem table rows)
    (tableBase : s.readReg64 .x23 = table.base + 24)
    (payload : s.readReg64 .x22 = encoded.base + BitVec.ofNat 64 off)
    (aligned : s.spAligned = true)
    (savedWidth : s.readReg64 .x26 ≠ 0#64 → s.mem.canRead (s.sp + 96#64) 8 = true)
    (previous : PreviousWireKey s (s.readReg64 .x22) wire.size)
    (within : RowsWithin wire rows)
    (index : (s.readReg64 .x25).toNat < rows.size) :
    PairKeyAccess s := by
  have row := currentPairTableRow items tableGrants tableBase index
  obtain ⟨rowFit, address, width⟩ := pairKeyWire_ofTable input items tableGrants tableBase within index
  rw [payload] at address
  have kindRead := row.readable 0
  change s.mem.canRead (pairKeyRow s + 0#64) 8 = true at kindRead
  rw [BitVec.add_zero] at kindRead
  refine ⟨aligned, kindRead, row.readable 1, row.readable 2, savedWidth, ?_, ?_⟩
  · intro _ nonzero i hi
    obtain ⟨start, n, fit, ptr, len⟩ := previous.saved nonzero
    rw [len] at hi
    rw [ptr, payload, BitVec.add_assoc (encoded.base + BitVec.ofNat 64 off), ← BitVec.ofNat_add]
    exact input.intervalRead grants (start := start + i) (n := 1) (by omega)
  · intro _ _ i hi
    rw [width] at hi
    rw [address, BitVec.add_assoc (encoded.base + BitVec.ofNat 64 off), ← BitVec.ofNat_add]
    exact input.intervalRead grants (start := rows[(s.readReg64 .x25).toNat].offset + i) (n := 1) (by omega)

end Discv5.ENRDecode.ARM64
