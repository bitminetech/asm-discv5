import ImportedProofs.Discv5ENRDecode.ARM64TableSignature
import ImportedProofs.Discv5ENRDecode.ARM64SequenceRow
import ImportedProofs.Discv5ENRDecode.ARM64SequenceGate

namespace Discv5.ENRDecode.ARM64
open Arm64 Image
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_read caller_region_contains_offset)
open Rlp.Layout Rlp.Reference

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

/-- Use the parser's canonical third row and the wire region to enter the
unsigned check. Missing rows and list rows reach the error epilogue before
the sequence field is touched. -/
theorem selectSequence {base : BitVec 64} {target : Callee → BitVec 64}
    {items : Region} {rows : Array Record} {s : State}
    (pc : s.pc = base + 0xcc) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (table : s.readReg64 .x23 = items.base + 24)
    (count : s.readReg64 .x24 = BitVec.ofNat 64 rows.size)
    (layout : ItemsAt s.mem.read8 items 24 rows)
    (grants : PublishedTable s.mem items rows) :
    ∃ t, Steps (program base target) s t ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.mem = s.mem ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x21 = s.readReg64 .x21 ∧
      (if 2 < rows.size ∧ (recordAt rows 2).kind = .bytes then
        t.pc = base + 0xf4 ∧
        t.readReg64 .x10 = s.readReg64 .x22 + BitVec.ofNat 64 (recordAt rows 2).offset ∧
        t.readReg64 .x11 = BitVec.ofNat 64 (recordAt rows 2).length
       else t.pc = base + 0x494) ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 24 → t.regs.read r = s.regs.read r) := by
  obtain ⟨a, sa, am, asp, run, a0, idx, a21, a22, a23, _, branch, aKept⟩ :=
    sequencePresentGate pc live loaded
  have sizeBound : rows.size < 2 ^ 64 := layout.1.2.2.2.2.2.1
  rw [count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt sizeBound] at branch
  by_cases present : 2 < rows.size
  · rw [if_neg (Nat.not_le.mpr present)] at branch
    have row : a.readReg64 .x23 + 64#64 = items.base + 88#64 := by
      rw [a23, table, BitVec.add_assoc]
      rfl
    have offs : a.readReg64 .x23 + 64#64 + 8#64 = items.base + 96#64 := by
      rw [row, BitVec.add_assoc]; rfl
    have len : a.readReg64 .x23 + 64#64 + 16#64 = items.base + 104#64 := by
      rw [row, BitVec.add_assoc]; rfl
    have enough : 24 + 32 * rows.size ≤ items.bytes := layout.1.2.2.2.1
    have readable (i : Nat) (fit : i + 8 ≤ 24 + 32 * rows.size) :
        a.mem.canRead (items.base + BitVec.ofNat 64 i) 8 = true := by
      rw [am]
      exact published_table_read layout grants i 8 fit
    have rowGrant : a.mem.canRead (a.readReg64 .x23 + 64#64) 8 = true :=
      row.symm ▸ readable 88 (by omega)
    have offGrant : a.mem.canRead (a.readReg64 .x23 + 64#64 + 8#64) 8 = true :=
      offs.symm ▸ readable 96 (by omega)
    have lenGrant : a.mem.canRead (a.readReg64 .x23 + 64#64 + 16#64) 8 = true :=
      len.symm ▸ readable 104 (by omega)
    obtain ⟨b, ab, bm, bsp, brun, b0, b21, selection, bKept⟩ :=
      sequenceRow branch run (am.symm ▸ loaded) idx rowGrant offGrant lenGrant
    obtain ⟨kindWord, offWord, lenWord, _⟩ := layout.2 ⟨2, present⟩
    have lookup : recordAt rows 2 = rows[2] := by
      simp [recordAt, Array.getElem?_eq_getElem present]
    change WordAt s.mem.read8 items.base 88 (if rows[2].kind = .bytes then 1 else 2) at kindWord
    change WordAt s.mem.read8 items.base 96 rows[2].offset at offWord
    change WordAt s.mem.read8 items.base 104 rows[2].length at lenWord
    rw [← lookup] at kindWord offWord lenWord
    have kindAt : a.mem.read64 (items.base + 88#64) =
        if (recordAt rows 2).kind = .bytes then 1#64 else 2#64 := by
      rw [am, Rlp.Layout.read_word_at kindWord]
      cases (recordAt rows 2).kind <;> rfl
    have offAt : a.mem.read64 (items.base + 96#64) = BitVec.ofNat 64 (recordAt rows 2).offset :=
      am.symm ▸ Rlp.Layout.read_word_at offWord
    have lenAt : a.mem.read64 (items.base + 104#64) = BitVec.ofNat 64 (recordAt rows 2).length :=
      am.symm ▸ Rlp.Layout.read_word_at lenWord
    change (if a.mem.read64 (a.readReg64 .x23 + 64#64) = 1#64 then b.pc = base + 0xf4 ∧
      b.readReg64 .x10 = a.readReg64 .x22 + a.mem.read64 (a.readReg64 .x23 + 64#64 + 8#64) ∧
      b.readReg64 .x11 = a.mem.read64 (a.readReg64 .x23 + 64#64 + 16#64)
      else b.pc = base + 0x494) at selection
    rw [offs, len, row, kindAt, offAt, lenAt, a22] at selection
    refine ⟨b, appendSteps sa ab, brun, bsp.trans asp, bm.trans am, b0.trans a0,
      b21.trans a21, ?_, fun r lower upper => (bKept r lower upper).trans (aKept r lower upper)⟩
    cases hk : (recordAt rows 2).kind <;> simpa [present, hk] using selection
  · rw [if_pos (Nat.le_of_not_gt present)] at branch
    exact ⟨a, sa, run, asp, am, a0, a21, by simpa [present] using branch, aKept⟩

private theorem inputBytes_wire {m : Memory} {wire : BitVec 64} {bytes : ByteArray}
    (payload : BytesAt m.read8 wire 0 bytes) (start width : Nat)
    (fits : start + width ≤ bytes.size) :
    Discv5.LoadBE.ARM64.inputBytes m (wire + BitVec.ofNat 64 start) width =
      (List.range width).map (fun i => bytes.data[start + i]!) := by
  induction width generalizing start with
  | zero => rfl
  | succ width ih =>
    have first : start < bytes.size := by omega
    have lane : m.read8 (wire + BitVec.ofNat 64 start) = bytes[start].toBitVec :=
      by simpa only [Nat.zero_add] using payload ⟨start, first⟩
    have atNext : wire + BitVec.ofNat 64 start + 1 = wire + BitVec.ofNat 64 (start + 1) := by
      rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl
    rw [Discv5.LoadBE.ARM64.inputBytes, lane, atNext, ih (start + 1) (by omega), List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, Nat.add_zero, Function.comp_def]
    congr 1
    · simp [getElem!_pos, first]; rfl
    · apply List.map_congr_left
      intro i _
      rw [show start + (i + 1) = start + 1 + i by omega]

/-- Complete the native sequence phase against the checked RLP table and
the original ByteList, including the conditional eight-byte output store. -/
theorem continueSequence {base : BitVec 64} {target : Callee → BitVec 64}
    {encoded items : Region} {off : Nat} {bytes : ByteArray} {rows : Array Record} {s : State}
    {imm : BitVec 26}
    (pc : s.pc = base + 0xcc) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (table : s.readReg64 .x23 = items.base + 24)
    (count : s.readReg64 .x24 = BitVec.ofNat 64 rows.size)
    (layout : ItemsAt s.mem.read8 items 24 rows) (wellFormed : WellFormed rows bytes)
    (grants : PublishedTable s.mem items rows)
    (input : EncodedAt s.mem encoded off bytes)
    (wire : s.readReg64 .x22 = encoded.base + BitVec.ofNat 64 off)
    (inputRead : ∀ x, encoded.Contains x → s.mem.canRead x 1 = true)
    (disp : target .loadBE - (base + 0x110) = imm.signExtend 64 <<< 2)
    (image : Discv5.LoadBE.ARM64.ImageLoaded (target .loadBE) s.mem)
    (codeExtent : (target .loadBE).toNat + 32 ≤ 2 ^ 64)
    (aligned : s.sp.toNat % 16 = 0) (linkAligned : (base + 0x114#64).toNat % 4 = 0)
    (write : s.mem.canWrite (s.readReg64 .x21 + 72) 8 = true)
    (apart : ∀ i < (program base target).code.length, ∀ j < 8,
      base + BitVec.ofNat 64 i ≠ s.readReg64 .x21 + 72 + BitVec.ofNat 64 j) :
    let row := recordAt rows 2
    let valid := (2 < rows.size ∧ row.kind = .bytes) ∧
      row.length ≤ 8 ∧ (row.length = 0 ∨ bytes.data[row.offset]! ≠ 0)
    let seq := Discv5.LoadBE.reference ((List.range row.length).map (fun i => bytes.data[row.offset + i]!))
    ∃ t, Steps (program base target) s t ∧ t.status = .Running ∧ t.sp = s.sp ∧
      t.pc = base + (if valid then 0x11c else 0x494) ∧
      t.mem = (if valid then s.mem.write64 (s.readReg64 .x21 + 72) (BitVec.ofNat 64 seq) else s.mem) ∧
      t.readReg64 .x0 = (if valid then 4 else s.readReg64 .x0) ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 24 → t.regs.read r = s.regs.read r) := by
  dsimp only
  let row := recordAt rows 2
  let range := encoded.base + BitVec.ofNat 64 off
  let payload := range + BitVec.ofNat 64 row.offset
  obtain ⟨a, sa, arun, asp, am, a0, a21, shape, kept⟩ :=
    selectSequence pc live loaded table count layout grants
  by_cases present : 2 < rows.size ∧ row.kind = .bytes
  · have present' : 2 < rows.size ∧ (recordAt rows 2).kind = .bytes := present
    rw [if_pos present'] at shape
    obtain ⟨site, data, width⟩ := shape
    rw [wire] at data
    have data' : a.readReg64 .x10 = payload := data
    have fit := wellFormed.record 2 present.1
    change 0 < row.items ∧ 2 + row.items ≤ rows.size ∧
      (match row.kind with
        | .bytes => row.items = 1 ∧ row.offset + row.length ≤ bytes.size
        | .list => Partition rows (2 + 1) (2 + row.items)) at fit
    rw [present.2] at fit
    have span : row.offset + row.length ≤ bytes.size := fit.2.2.2
    have extent := input.sized.1
    change encoded.base.toNat + encoded.bytes ≤ 2^64 at extent
    have dataBound : payload.toNat + row.length ≤ 2 ^ 64 := by
      have first := Nat.mod_le (encoded.base.toNat + (BitVec.ofNat 64 off).toNat) (2^64)
      have next := Nat.mod_le (range.toNat + (BitVec.ofNat 64 row.offset).toNat) (2^64)
      have offN := Nat.mod_le off (2^64)
      have rowN := Nat.mod_le row.offset (2^64)
      change payload.toNat ≤ _ at next
      change range.toNat ≤ _ at first
      rw [BitVec.toNat_ofNat] at next first
      have := input.fits
      omega
    have widthBound : row.length < 2^64 := by
      have bytesBound : bytes.size < 2^64 := input.countWord.1
      omega
    have readable : Discv5.LoadBE.ARM64.Readable a.mem (a.readReg64 .x10) row.length := by
      intro i hi
      rw [am, data', show payload = range + BitVec.ofNat 64 row.offset from rfl,
        BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inputRead _ (input.lane (by omega : row.offset + i < bytes.size))
    have grant : a.mem.canWrite (a.readReg64 .x21 + 72) 8 = true := am.symm ▸ (a21.symm ▸ write)
    have separation : ∀ i < (program base target).code.length, ∀ j < 8,
        base + BitVec.ofNat 64 i ≠ a.readReg64 .x21 + 72 + BitVec.ofNat 64 j :=
      a21.symm ▸ apart
    obtain ⟨t, after, trun, tsp, tpc, tm, t0, held⟩ := checkAndPublishSequence site arun (am.symm ▸ loaded)
      disp widthBound width (am.symm ▸ image) codeExtent (data'.symm ▸ dataBound) readable
      (asp.symm ▸ aligned) linkAligned grant separation
    have values := inputBytes_wire input.payloadAt row.offset row.length span
    have prefixByte : row.length = 0 ∨ a.mem.read8 (a.readReg64 .x10) ≠ 0 ↔
        row.length = 0 ∨ bytes.data[row.offset]! ≠ 0 := by
      by_cases zero : row.length = 0
      · simp [zero]
      · have inside : row.offset < bytes.size := by omega
        have actual : a.mem.read8 (a.readReg64 .x10) = bytes[row.offset].toBitVec := by
          rw [am, data']
          simpa only [Nat.zero_add] using input.payloadAt ⟨row.offset, inside⟩
        simp only [zero, false_or, actual, getElem!_pos bytes.data row.offset inside]
        exact not_congr (by
          constructor
          · intro h
            exact UInt8.eq_of_toBitVec_eq h
          · intro h
            change bytes.data[row.offset].toBitVec = _
            rw [h]
            rfl)
    have valid : (row.length ≤ 8 ∧ (row.length = 0 ∨ a.mem.read8 (a.readReg64 .x10) ≠ 0)) =
        (row.length ≤ 8 ∧ (row.length = 0 ∨ bytes.data[row.offset]! ≠ 0)) :=
      propext (and_congr_right (fun _ => prefixByte))
    rw [am, a21, data', values] at tm
    simp only [valid] at tpc
    simp only [valid, a0] at t0
    have wordRead : a.mem.read8 (a.readReg64 .x10) = s.mem.read8 payload :=
      am.symm ▸ (data'.symm ▸ rfl)
    rw [← wordRead] at tm
    simp only [valid] at tm
    refine ⟨t, appendSteps sa after, trun, tsp.trans asp, ?_, ?_, ?_, fun r lo hi => (held r lo hi).trans (kept r lo hi)⟩
    · simpa [row, present] using tpc
    · simpa [row, present] using tm
    · simpa [row, present] using t0
  · rw [if_neg present] at shape
    have failure : ¬ ((2 < rows.size ∧ row.kind = .bytes) ∧
        row.length ≤ 8 ∧ (row.length = 0 ∨ bytes.data[row.offset]! ≠ 0)) := fun h => present h.1
    refine ⟨a, sa, arun, asp, ?_, ?_, ?_, kept⟩
    · simpa [row, failure] using shape
    · simpa [row, failure] using am
    · simpa [row, failure] using a0

end Discv5.ENRDecode.ARM64
