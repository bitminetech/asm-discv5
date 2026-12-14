import ImportedProofs.Discv5ENRDecode.ARM64PairInvariant
import ImportedProofs.Discv5ENRDecode.RowGeometry

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Rlp.Layout Rlp.Reference

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def wireRowBytes (wire : ByteArray) (row : Record) : ByteArray :=
  wire.extract row.offset (row.offset + row.length)

def exactPreviousKey (s : State) (key : Option Record) : Prop :=
  match key with
  | none => s.readReg64 .x26 = 0#64
  | some row =>
    s.readReg64 .x26 ≠ 0#64 ∧
    s.readReg64 .x26 = s.readReg64 .x22 + BitVec.ofNat 64 row.offset ∧
    (s.mem.read64 (s.sp + 96#64)).toNat = row.length

theorem rowBytesLength {wire : ByteArray} {row : Record}
    (fit : row.offset + row.length ≤ wire.size) :
    (wireRowBytes wire row).data.toList.length = row.length := by
  simp [wireRowBytes, Array.length_toList]
  omega

theorem rowByte {m encoded off wire row} (input : EncodedAt m encoded off wire)
    (fit : row.offset + row.length ≤ wire.size) (i : Nat)
    (index : i < (wireRowBytes wire row).data.toList.length) :
    readPayload m (encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 row.offset) i =
      (wireRowBytes wire row).data.toList[i].toBitVec := by
  have usable : i < row.length := by rwa [rowBytesLength fit] at index
  have bound : row.offset + i < wire.size := by omega
  have read := input.payloadAt ⟨row.offset + i, bound⟩
  simp only [Nat.zero_add] at read
  change m.read8 (encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 (row.offset + i)) =
    wire[row.offset + i].toBitVec at read
  rw [readPayload, BitVec.add_assoc (encoded.base + BitVec.ofNat 64 off), ← BitVec.ofNat_add, read]
  have extracted : i < (wireRowBytes wire row).size := by simpa only [Array.length_toList] using index
  change wire[row.offset + i].toBitVec = (wireRowBytes wire row)[i].toBitVec
  exact congrArg UInt8.toBitVec (ByteArray.getElem_extract extracted).symm

private theorem pointerNonzero {m encoded off wire start}
    (input : EncodedAt m encoded off wire) (inside : start < wire.size) :
    encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 start ≠ 0#64 := by
  have extent := input.sized.1
  change encoded.base.toNat + encoded.bytes ≤ 2^64 at extent
  have lower := input.lower
  have fits := input.fits
  have offFits : off + start < 2 ^ 64 := by omega
  have allFits : encoded.base.toNat + (off + start) < 2 ^ 64 := by omega
  intro zero
  have eq := congrArg BitVec.toNat zero
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt offFits, Nat.mod_eq_of_lt allFits] at eq
  change encoded.base.toNat + (off + start) = 0 at eq
  omega

theorem pairKeyAccepted_canonical {base target encoded table out stack off wire rows s key}
    (inv : PairInvariant base target encoded table out stack off wire rows s)
    (within : RowsWithin wire rows)
    (index : (s.readReg64 .x25).toNat < rows.size)
    (previous : exactPreviousKey s key)
    (previousFit : ∀ r, key = some r → r.offset + r.length ≤ wire.size) :
    let row := recordAt rows (s.readReg64 .x25).toNat
    pairKeyAccepted s ↔ row.kind = .bytes ∧
      ∀ prev, key = some prev →
        EthLib.Networking.Enr.keyLt (wireRowBytes wire prev) (wireRowBytes wire row) := by
  let row := recordAt rows (s.readReg64 .x25).toNat
  have item := currentPairTableRow inv.memory.items inv.memory.tableRead inv.atTable index
  have itemKind : s.mem.read64 (pairKeyRow s) = 1#64 ↔ row.kind = .bytes := by
    have tag : s.mem.read64 (pairKeyRow s) = if row.kind = .bytes then 1#64 else 2#64 := by
      simpa only [row, recordAt, Array.getElem?_eq_getElem index] using item.kind
    rw [tag]
    split <;> simp_all only [BitVec.reduceEq]
  have ⟨fit, keyAddr, keyWidth⟩ := pairKeyWire_ofTable
    inv.memory.input inv.memory.items inv.memory.tableRead inv.atTable within index
  rw [← show row = rows[(s.readReg64 .x25).toNat] by
    simp only [row, recordAt, Array.getElem?_eq_getElem index, Option.getD_some]] at fit keyAddr keyWidth
  change pairKeyAccepted s ↔ row.kind = .bytes ∧
    ∀ prev, key = some prev →
      EthLib.Networking.Enr.keyLt (wireRowBytes wire prev) (wireRowBytes wire row)
  rw [pairKeyAccepted, itemKind]
  cases key with
  | none => simp [exactPreviousKey] at previous; simp [previous]
  | some prev =>
    obtain ⟨nonzero, prevAddr, prevWidth⟩ := previous
    have prevFit := previousFit prev rfl
    have prevLen := rowBytesLength prevFit
    have nextLen := rowBytesLength fit
    have cmp := orderedFrom_drop (wireRowBytes wire prev).data.toList (wireRowBytes wire row).data.toList
      (readPayload s.mem (s.readReg64 .x26)) (readPayload s.mem (pairKeyAddress s)) 0
      (Nat.zero_le _)
      (by rw [prevAddr, inv.atWire]; exact rowByte inv.memory.input prevFit)
      (by rw [keyAddr, inv.atWire]; exact rowByte inv.memory.input fit)
    rw [prevLen, nextLen] at cmp
    simp [nonzero, prevWidth, keyWidth, cmp, EthLib.Networking.Enr.keyLt]

theorem exactPreviousKey_afterAdvance {base target encoded table out stack off wire rows s prepared t}
    (loan : PairLoan base target encoded table out stack)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (inv : PairInvariant base target encoded table out stack off wire rows s)
    (advanced : PairCursorAdvanced base s prepared t) :
    exactPreviousKey t (some (recordAt rows (s.readReg64 .x25).toNat)) := by
  have within := decode_rowsWithin parsed
  obtain ⟨after, addr, width⟩ := pairInvariant_afterAdvance loan within inv advanced
  have count : rows.size < 2 ^ 64 := inv.memory.items.1.2.2.2.2.2.1
  have active := advanced.1
  rw [inv.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt count] at active
  have next := pairValueIndex_ofTable inv.memory.items inv.count active advanced.2.2.1
  have offset := decodedNonlastOffset parsed (s.readReg64 .x25).toNat next
  refine ⟨?_, addr, width⟩
  rw [addr, after.atWire]
  exact pointerNonzero after.memory.input offset

end Discv5.ENRDecode.ARM64
