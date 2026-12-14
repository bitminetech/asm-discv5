import ImportedProofs.Discv5ENRDecode.ARM64PairLoan

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Zero.ARM64 (Within)
open Rlp.Layout Rlp.Reference

theorem pairContinueAccess_ofLoans {base target encoded table out stack off wire rows s}
    {slotOff keyOff keyLen : Nat}
    (loan : PairLoan base target encoded table out stack)
    (memory : PairMemory base target encoded table out stack off wire rows s.mem)
    (within : RowsWithin wire rows)
    (atTable : s.readReg64 .x23 = table.base + 24)
    (atWire : s.readReg64 .x22 = encoded.base + BitVec.ofNat 64 off)
    (output : s.readReg64 .x21 = out.base)
    (slot : s.readReg64 .x17 = out.base + BitVec.ofNat 64 slotOff)
    (fit : slotOff + 24 ≤ out.bytes)
    (atValue : s.readReg64 .x12 = pairNextValueRow s)
    (valueIndex : (s.readReg64 .x25).toNat + 1 < rows.size)
    (atKey : s.readReg64 .x14 = s.readReg64 .x22 + BitVec.ofNat 64 keyOff)
    (keyWidth : (s.readReg64 .x15).toNat = keyLen)
    (keyFit : keyOff + keyLen ≤ wire.size)
    (aligned : s.sp.toNat % 16 = 0) :
    PairContinueAccess base target s := by
  let i := (s.readReg64 .x25).toNat + 1
  let row := rows[i]'valueIndex
  have address : pairNextValueRow s = pairTableAddress table i :=
    pairNextValueRow_eq memory.items atTable valueIndex
  have rowBefore : PairTableRow s.mem (pairNextValueRow s) row :=
    nextPairTableRow memory.items memory.tableRead atTable valueIndex
  have effect := PairMemoryEffect.slot (base := base) (stack := stack) loan.outValid fit slot
  have after := pairMemory_after loan memory effect
  have rowAfter : PairTableRow (pairSlotMemory base s) (s.readReg64 .x12) row := by
    rw [atValue, address]
    exact pairTableRow after.items after.tableRead valueIndex
  refine ⟨pairSlotAccess_ofTable memory.items memory.tableRead (atValue.trans address)
    valueIndex slot loan.outValid fit memory.outputWrite loan.tableApart loan.codeOut,
    after.keyTable, ?_, ?_, ?_, ?_⟩
  · intro kind
    have rowBytes : row.kind = .bytes := by
      have equal := rowBefore.kind
      rw [← atValue, kind] at equal
      by_contra h
      rw [if_neg h] at equal
      contradiction
    have fields := pairDispatchValue (base := base) (s := s) (atValue.symm ▸ rowBefore) rowBytes
    have wireFit := within i valueIndex
    rw [recordAt, Array.getElem?_eq_getElem valueIndex] at wireFit
    exact pairFieldAccess_ofWire after.input after.wireRead
      (fields.1.trans (congrArg (· + BitVec.ofNat 64 row.offset) atWire)) fields.2 wireFit
      output loan.outValid (Nat.le_trans (by decide) loan.outFit)
      after.outputWrite after.outputRead loan.wireApart loan.codeOut after.loadImage
      loan.loadExtent aligned loan.returnAligned after.copyImage loan.copyReturn
      (by rintro a ⟨j, hj, rfl⟩; exact loan.copyOut j hj)
  · rw [atKey, atWire, keyWidth]
    exact after.input.intervalRead after.wireRead keyFit
  · rw [← atValue]
    exact rowAfter.readable 3
  · intro j hj hit
    rw [output, ← BitVec.add_zero out.base] at hit
    have outHit := sliceInRegion loan.outValid (off := 0) (n := 136)
      (Nat.le_trans (by decide) loan.outFit) hit
    change out.Contains (pairNextValueRow s + BitVec.ofNat 64 24 + BitVec.ofNat 64 j) at outHit
    rw [address, BitVec.add_assoc, ← BitVec.ofNat_add, pairTableAddress_lane] at outHit
    have extent := memory.items.1.2.2.2.1
    have tableHit := caller_region_contains_offset table memory.items.1.1.1
      (24 + 32 * i + (24 + j)) (by omega)
    exact loan.tableApart _ ⟨tableHit, outHit⟩

end Discv5.ENRDecode.ARM64
