import ImportedProofs.Discv5ENRDecode.ARM64PublishedKeyMemory
import Reference.Discv5ENRDecodeEthLib

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Rlp.Layout Rlp.Reference
open EthLib.Serialization.Rlp (Item)
open EthLib.Networking.Enr (KEY_ID readPairs)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

theorem rowBytes_eq_iff {m encoded off wire row}
    (input : EncodedAt m encoded off wire)
    (fit : row.offset + row.length ≤ wire.size) (expected : ByteArray) :
    wireRowBytes wire row = expected ↔
      row.length = expected.size ∧ ∀ i, (inside : i < expected.size) →
        readPayload m (encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 row.offset) i =
          expected[i].toBitVec := by
  have len := rowBytesLength fit
  constructor
  · intro eq
    subst expected
    exact ⟨len.symm, fun i inside => rowByte input fit i (by exact inside)⟩
  · rintro ⟨size, bytes⟩
    apply ByteArray.ext
    apply Array.toList_inj.mp
    apply List.ext_getElem
    · exact len.trans size
    · intro i actual target
      have atByte := rowByte input fit i actual
      exact UInt8.toBitVec_inj.mp (atByte.symm.trans (bytes i (by exact target)))

private theorem appendBits {width low : Nat} {a b : BitVec width} {x y : BitVec low} :
    a ++ x = b ++ y ↔ a = b ∧ x = y := by
  constructor
  · intro eq
    have upper := congrArg (fun v : BitVec (width + low) => v.extractLsb' low width) eq
    have lower := congrArg (fun v : BitVec (width + low) => v.extractLsb' 0 low) eq
    dsimp only at upper lower
    rw [BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_left] at upper
    rw [BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_right] at lower
    exact ⟨upper, lower⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem nativeRead16 {m : Memory} {p : BitVec 64} {a b : BitVec 8} :
    m.read16 p = b ++ a ↔ readPayload m p 0 = a ∧ readPayload m p 1 = b := by
  change m.read8 (p + 1#64) ++ m.read8 (p + 0#64) = b ++ a ↔
    m.read8 (p + 0#64) = a ∧ m.read8 (p + 1#64) = b
  rw [appendBits, and_comm]

theorem fieldWordID {m encoded off wire row}
    (input : EncodedAt m encoded off wire) (fit : row.offset + row.length ≤ wire.size) :
    wireRowBytes wire row = KEY_ID ↔
      row.length = 2 ∧ m.read16 (encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 row.offset) =
        0x6469#16 := by
  let p := encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 row.offset
  change wireRowBytes wire row = KEY_ID ↔ row.length = 2 ∧ m.read16 p = 0x64#8 ++ 0x69#8
  rw [rowBytes_eq_iff input fit, nativeRead16]
  change row.length = 2 ∧ (∀ i, (h : i < KEY_ID.size) → readPayload m p i = KEY_ID[i].toBitVec) ↔ _
  refine and_congr_right fun _ => ⟨fun reads => ⟨reads 0 (by decide), reads 1 (by decide)⟩, ?_⟩
  rintro ⟨a, b⟩ i h
  change i < 2 at h
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact a
  · exact b

theorem fieldWordV4 {m encoded off wire row}
    (input : EncodedAt m encoded off wire) (fit : row.offset + row.length ≤ wire.size) :
    wireRowBytes wire row = schemeV4 ↔
      row.length = 2 ∧ m.read16 (encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 row.offset) =
        0x3476#16 := by
  let p := encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 row.offset
  change wireRowBytes wire row = schemeV4 ↔ row.length = 2 ∧ m.read16 p = 0x34#8 ++ 0x76#8
  rw [rowBytes_eq_iff input fit, nativeRead16]
  change row.length = 2 ∧ (∀ i, (h : i < schemeV4.size) → readPayload m p i = schemeV4[i].toBitVec) ↔ _
  refine and_congr_right fun _ => ⟨fun reads => ⟨reads 0 (by decide), reads 1 (by decide)⟩, ?_⟩
  rintro ⟨a, b⟩ i h
  change i < 2 at h
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact a
  · exact b

private theorem nativeSecpPrefix (m : Memory) (p : BitVec 64) :
    m.read64 p = 0x6b36353270636573#64 ↔
      readPayload m p 0 = 0x73#8 ∧ readPayload m p 1 = 0x65#8 ∧
      readPayload m p 2 = 0x63#8 ∧ readPayload m p 3 = 0x70#8 ∧
      readPayload m p 4 = 0x32#8 ∧ readPayload m p 5 = 0x35#8 ∧
      readPayload m p 6 = 0x36#8 ∧ readPayload m p 7 = 0x6b#8 := by
  change m.read64 p = 0x6b#8 ++ 0x36#8 ++ 0x35#8 ++ 0x32#8 ++ 0x70#8 ++ 0x63#8 ++ 0x65#8 ++ 0x73#8 ↔ _
  unfold Memory.read64 readPayload
  repeat rw [appendBits]
  tauto

theorem fieldWordSecp {m encoded off wire row}
    (input : EncodedAt m encoded off wire) (fit : row.offset + row.length ≤ wire.size) :
    wireRowBytes wire row = keySecp256k1 ↔
      row.length = 9 ∧
      let p := encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 row.offset
      m.read64 p = 0x6b36353270636573#64 ∧ m.read8 (p + 8#64) = 0x31#8 := by
  let p := encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 row.offset
  rw [rowBytes_eq_iff input fit]
  change row.length = 9 ∧
    (∀ i, (h : i < keySecp256k1.size) → readPayload m p i = keySecp256k1[i].toBitVec) ↔
    row.length = 9 ∧ (m.read64 p = 0x6b36353270636573#64 ∧ readPayload m p 8 = 0x31#8)
  rw [nativeSecpPrefix]
  refine and_congr_right fun _ => ⟨fun read => ⟨⟨read 0 (by decide), read 1 (by decide),
    read 2 (by decide), read 3 (by decide), read 4 (by decide), read 5 (by decide),
    read 6 (by decide), read 7 (by decide)⟩, read 8 (by decide)⟩, ?_⟩
  rintro ⟨⟨b0, b1, b2, b3, b4, b5, b6, b7⟩, b8⟩ i h
  change i < 9 at h
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact b0
  · exact b1
  · exact b2
  · exact b3
  · exact b4
  · exact b5
  · exact b6
  · exact b7
  · exact b8

private theorem fieldCase_id (s : State) :
    fieldCase s = .id ↔ (s.readReg64 .x15 = 2#64 ∧ s.mem.read16 (s.readReg64 .x14) = 0x6469#16) ∧
      (s.readReg64 .x11 = 2#64 ∧ s.mem.read16 (s.readReg64 .x10) = 0x3476#16) := by
  unfold fieldCase
  repeat' first | split | simp_all

private theorem fieldCase_invalidId (s : State) :
    fieldCase s = .invalidId ↔ (s.readReg64 .x15 = 2#64 ∧ s.mem.read16 (s.readReg64 .x14) = 0x6469#16) ∧
      ¬ (s.readReg64 .x11 = 2#64 ∧ s.mem.read16 (s.readReg64 .x10) = 0x3476#16) := by
  unfold fieldCase
  repeat' first | split | simp_all

private theorem fieldCase_secp (s : State) :
    fieldCase s = .secp ↔ s.readReg64 .x15 = 9#64 ∧
      (s.mem.read64 (s.readReg64 .x14) = 0x6b36353270636573#64 ∧
        s.mem.read8 (s.readReg64 .x14 + 8#64) = 0x31#8) := by
  unfold fieldCase
  repeat' first | split | simp_all

theorem requiredFieldCases {encoded off wire key value s}
    (input : EncodedAt s.mem encoded off wire)
    (keyFit : key.offset + key.length ≤ wire.size)
    (valueFit : value.offset + value.length ≤ wire.size)
    (keyAddr : s.readReg64 .x14 = encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 key.offset)
    (valAddr : s.readReg64 .x10 = encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 value.offset)
    (keyLength : (s.readReg64 .x15).toNat = key.length)
    (valLength : (s.readReg64 .x11).toNat = value.length) :
    let id := wireRowBytes wire key = KEY_ID
    let v4 := wireRowBytes wire value = schemeV4
    let secp := wireRowBytes wire key = keySecp256k1
    (fieldCase s = .id ↔ id ∧ v4) ∧
      (fieldCase s = .invalidId ↔ id ∧ ¬v4) ∧
      (fieldCase s = .secp ↔ secp) ∧ (s.readReg64 .x11 = 33#64 ↔ value.length = 33) := by
  have len {x : BitVec 64} {n : Nat} (eq : x.toNat = n) {bytes : Nat}
      (bounded : bytes < 2^64) : x = BitVec.ofNat 64 bytes ↔ n = bytes := by
    rw [← BitVec.toNat_inj, eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bounded]
  have k2 : s.readReg64 .x15 = 2#64 ↔ key.length = 2 := len keyLength (by decide)
  have k9 : s.readReg64 .x15 = 9#64 ↔ key.length = 9 := len keyLength (by decide)
  have v2 : s.readReg64 .x11 = 2#64 ↔ value.length = 2 := len valLength (by decide)
  have v33 : s.readReg64 .x11 = 33#64 ↔ value.length = 33 := len valLength (by decide)
  refine ⟨?_, ?_, ?_, v33⟩
  · rw [fieldCase_id, k2, v2, keyAddr, valAddr, fieldWordID input keyFit, fieldWordV4 input valueFit]
  · rw [fieldCase_invalidId, k2, v2, keyAddr, valAddr, fieldWordID input keyFit, fieldWordV4 input valueFit]
  · rw [fieldCase_secp, k9, keyAddr, fieldWordSecp input keyFit]

def requiredPairMask (key : ByteArray) (item : EthLib.Serialization.Rlp.Item) : BitVec 64 :=
  match item with
  | .list _ => 0
  | .bytes value =>
    if key = KEY_ID ∧ value = schemeV4 then 1
    else if key = keySecp256k1 ∧ value.size = 33 then 2 else 0

def publishPairKey (before : List UInt8) (key : ByteArray) (item : Item) : List UInt8 :=
  match item with
  | .list _ => before
  | .bytes value =>
    if key = keySecp256k1 ∧ value.size = 33 then value.data.toList else before

theorem requiredPairAdvance {base target encoded table out stack off wire rows s prepared t}
    (loan : PairLoan base target encoded table out stack)
    (within : RowsWithin wire rows)
    (inv : PairInvariant base target encoded table out stack off wire rows s)
    (advance : PairCursorAdvanced base s prepared t) :
    let i := (s.readReg64 .x25).toNat
    let key := wireRowBytes wire (recordAt rows i)
    let value := itemAt rows wire (i + 1)
    t.readReg64 .x28 = s.readReg64 .x28 ||| requiredPairMask key value ∧
      publishedKeyBytes t.mem out.base = publishPairKey (publishedKeyBytes s.mem out.base) key value := by
  obtain ⟨active, _, present, setup, result, accepted⟩ := advance
  have count : rows.size < 2 ^ 64 := inv.memory.items.1.2.2.2.2.2.1
  rw [inv.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt count] at active
  let i := (s.readReg64 .x25).toNat
  let key := recordAt rows i
  let value := recordAt rows (i + 1)
  let d := pairDispatchState base prepared
  have next := pairValueIndex_ofTable inv.memory.items inv.count active present
  have keyIndex : i < rows.size := active
  have valueIndex : i + 1 < rows.size := next
  have keyEq : key = rows[i] := by
    simp only [key, recordAt, Array.getElem?_eq_getElem keyIndex, Option.getD_some]
  have valueEq : value = rows[i + 1] := by
    simp only [value, recordAt, Array.getElem?_eq_getElem valueIndex, Option.getD_some]
  have rowAddr : prepared.readReg64 .x12 = pairTableAddress table (i + 1) := by
    rw [setup.row, pairNextValueRow_eq inv.memory.items inv.atTable next]
  have effect : PairMemoryEffect out stack s.mem prepared.mem := by
    rw [setup.memory, inv.sp]
    exact PairMemoryEffect.saveWidth
  have before := pairMemory_after loan inv.memory effect
  have lane : PairTableRow prepared.mem (prepared.readReg64 .x12) value := by
    rw [rowAddr, valueEq]
    exact pairTableRow before.items before.tableRead next
  have pOut : prepared.readReg64 .x21 = out.base :=
    (setup.regs 21#5 (by decide) (by decide)).trans inv.output
  have slot : prepared.readReg64 .x17 = out.base + BitVec.ofNat 64 (pairSlotOffset s) := by
    rw [setup.output, pairOutputAddress_eq, inv.output]
  have slotEffect := PairMemoryEffect.slot (base := base) (stack := stack) loan.outValid
    (Nat.le_trans (pairSlotOffset_fits present) loan.outFit) slot
  have after := pairMemory_after loan before slotEffect
  have prev := setup.regs 28#5 (by decide) (by decide)
  have dMask : d.readReg64 .x28 = s.readReg64 .x28 := by
    simpa (config := {decide := true}) [d, pairDispatchState, dispatchAddress, Reg.x28, Reg.x10, Reg.x11, Reg.x16] using prev
  have wirePtr := (setup.regs 22#5 (by decide) (by decide)).trans inv.atWire
  have afterSlot := pairSlot_keepsPublishedKey loan inv present setup (base := base)
  have dOut : d.readReg64 .x21 = out.base := by
    simpa (config := {decide := true}) [d, pairDispatchState, dispatchAddress, Reg.x21, Reg.x10, Reg.x11, Reg.x16] using pOut
  by_cases bytes : value.kind = .bytes
  · have string : prepared.mem.read64 (prepared.readReg64 .x12) = 1#64 := by
      rw [lane.kind, if_pos bytes]
      rfl
    have dValue := pairDispatchValue (base := base) lane bytes
    have dKey := pairKeyWire_ofTable inv.memory.input inv.memory.items inv.memory.tableRead inv.atTable within active
    rw [← keyEq] at dKey
    have dKeyAddr : d.readReg64 .x14 = encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 key.offset := by
      have e := setup.key.trans (dKey.2.1.trans (congrArg (· + _) inv.atWire))
      simpa (config := {decide := true}) [d, pairDispatchState, dispatchAddress, Reg.x14, Reg.x10, Reg.x11, Reg.x16] using e
    have dKeyLength : (d.readReg64 .x15).toNat = key.length := by
      have e := (congrArg BitVec.toNat setup.width).trans dKey.2.2
      simpa (config := {decide := true}) [d, pairDispatchState, dispatchAddress, Reg.x15, Reg.x10, Reg.x11, Reg.x16] using e
    have valueFit : value.offset + value.length ≤ wire.size := within (i + 1) next
    have valueLen : (d.readReg64 .x11).toNat = value.length := by
      change ((pairDispatchState base prepared).readReg64 .x11).toNat = _
      rw [dValue.2, BitVec.toNat_ofNat]
      have b : wire.size < 2 ^ 64 := after.input.countWord.1
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨okId, _, secp, width⟩ := requiredFieldCases (s := d) after.input
      dKey.1 valueFit dKeyAddr (dValue.1.trans (congrArg (· + _) wirePtr)) dKeyLength valueLen
    have size : (wireRowBytes wire value).size = value.length := rowBytesLength valueFit
    have valueAt := wireRowBytes_item (wire := wire) valueIndex bytes
    constructor
    · rw [result.mask, pairContinuedMask]
      change (if prepared.mem.read64 (prepared.readReg64 .x12) = 1#64 then stringFieldMask d
        else prepared.readReg64 .x28) = s.readReg64 .x28 |||
          requiredPairMask (wireRowBytes wire key) (itemAt rows wire (i + 1))
      simp only [if_pos string, stringFieldMask, dMask, okId, secp, width, valueAt, requiredPairMask]
      change (if _ then _ else if wireRowBytes wire key = keySecp256k1 ∧ value.length = 33 then _ else _) =
        s.readReg64 .x28 ||| (if _ then _ else if wireRowBytes wire key = keySecp256k1 ∧
          (wireRowBytes wire value).size = 33 then _ else _)
      rw [size]
      split
      · rfl
      · split <;> simp
    · change publishedKeyBytes t.mem out.base =
        publishPairKey (publishedKeyBytes s.mem out.base) (wireRowBytes wire key) (itemAt rows wire (i + 1))
      rw [result.memory, pairContinuedMemory, if_pos string, valueAt, publishPairKey]
      change publishedKeyBytes (stringFieldMemory d) out.base =
        if wireRowBytes wire key = keySecp256k1 ∧ (wireRowBytes wire value).size = 33 then _ else _
      rw [size]
      by_cases recognized : wireRowBytes wire key = keySecp256k1
      · have isSecp := secp.mpr recognized
        have correct : d.readReg64 .x11 = 33#64 := by
          by_contra wrong
          exact accepted ⟨string, .inr ⟨isSecp, wrong⟩⟩
        rw [if_pos ⟨recognized, width.mp correct⟩, ← dOut, stringField_publishesKey d isSecp correct]
        rw [dValue.1.trans (congrArg (· + _) wirePtr), ← width.mp correct]
        exact copiedWireInterval after.input valueFit
      · rw [if_neg (fun h => recognized h.1), ← dOut, stringField_keepsPublishedKey d (fun h => recognized (secp.mp h))]
        change publishedKeyBytes (pairSlotMemory base prepared) (d.readReg64 .x21) = _
        rw [dOut]
        exact afterSlot
  · have list : value.kind = .list := by
      cases h : value.kind
      · exact (bytes h).elim
      · rfl
    have string : prepared.mem.read64 (prepared.readReg64 .x12) ≠ 1#64 := by
      rw [lane.kind, if_neg bytes]
      decide
    have item : itemAt rows wire (i + 1) =
        .list ((childrenOf rows (i + 1)).map (itemAt rows wire)) := by
      rw [itemAt.eq_def, dif_pos valueIndex]
      dsimp only
      change (match value.kind with | .bytes => _ | .list => _) = _
      simp only [list, List.map_subtype, List.unattach_attach]
    constructor
    · rw [result.mask, pairContinuedMask, if_neg string, prev]
      change s.readReg64 .x28 = s.readReg64 .x28 ||| requiredPairMask _ (itemAt rows wire (i + 1))
      simp [item, requiredPairMask]
    · change publishedKeyBytes t.mem out.base =
        publishPairKey (publishedKeyBytes s.mem out.base) (wireRowBytes wire key) (itemAt rows wire (i + 1))
      rw [result.memory, pairContinuedMemory, if_neg string, item, publishPairKey]
      exact afterSlot

theorem validPairNeverRejected {base target encoded table out stack off wire rows s prepared}
    (loan : PairLoan base target encoded table out stack)
    (within : RowsWithin wire rows)
    (inv : PairInvariant base target encoded table out stack off wire rows s)
    (active : (s.readReg64 .x25).toNat < rows.size)
    (present : pairValuePresent s)
    (setup : PairValueSetup s prepared)
    (idCorrect : wireRowBytes wire (recordAt rows (s.readReg64 .x25).toNat) = KEY_ID →
      itemAt rows wire ((s.readReg64 .x25).toNat + 1) = .bytes schemeV4)
    (secpCorrect : wireRowBytes wire (recordAt rows (s.readReg64 .x25).toNat) = keySecp256k1 →
      ∃ data : ByteArray, itemAt rows wire ((s.readReg64 .x25).toNat + 1) = .bytes data ∧ data.size = 33) :
    ¬ pairContinuedRejected base prepared := by
  let i := (s.readReg64 .x25).toNat
  let key := recordAt rows i
  let value := recordAt rows (i + 1)
  let d := pairDispatchState base prepared
  have next := pairValueIndex_ofTable inv.memory.items inv.count active present
  have keyIndex : i < rows.size := active
  have valueIndex : i + 1 < rows.size := next
  have keyEq : key = rows[i] := by
    simp only [key, recordAt, Array.getElem?_eq_getElem keyIndex, Option.getD_some]
  have valueEq : value = rows[i + 1] := by
    simp only [value, recordAt, Array.getElem?_eq_getElem valueIndex, Option.getD_some]
  have rowAddr : prepared.readReg64 .x12 = pairTableAddress table (i + 1) := by
    rw [setup.row, pairNextValueRow_eq inv.memory.items inv.atTable next]
  have effect : PairMemoryEffect out stack s.mem prepared.mem := by
    rw [setup.memory, inv.sp]
    exact PairMemoryEffect.saveWidth
  have before := pairMemory_after loan inv.memory effect
  have lane : PairTableRow prepared.mem (prepared.readReg64 .x12) value := by
    rw [rowAddr, valueEq]
    exact pairTableRow before.items before.tableRead next
  have slot : prepared.readReg64 .x17 = out.base + BitVec.ofNat 64 (pairSlotOffset s) := by
    rw [setup.output, pairOutputAddress_eq, inv.output]
  have slotEffect := PairMemoryEffect.slot (base := base) (stack := stack) loan.outValid
    (Nat.le_trans (pairSlotOffset_fits present) loan.outFit) slot
  have after := pairMemory_after loan before slotEffect
  have wirePtr := (setup.regs 22#5 (by decide) (by decide)).trans inv.atWire
  by_cases bytes : value.kind = .bytes
  · have dValue := pairDispatchValue (base := base) lane bytes
    have dKey := pairKeyWire_ofTable inv.memory.input inv.memory.items inv.memory.tableRead inv.atTable within active
    rw [← keyEq] at dKey
    have dKeyAddr : d.readReg64 .x14 = encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 key.offset := by
      have e := setup.key.trans (dKey.2.1.trans (congrArg (· + _) inv.atWire))
      simpa (config := {decide := true}) [d, pairDispatchState, dispatchAddress, Reg.x14, Reg.x10, Reg.x11, Reg.x16] using e
    have dKeyLength : (d.readReg64 .x15).toNat = key.length := by
      have e := (congrArg BitVec.toNat setup.width).trans dKey.2.2
      simpa (config := {decide := true}) [d, pairDispatchState, dispatchAddress, Reg.x15, Reg.x10, Reg.x11, Reg.x16] using e
    have valueFit : value.offset + value.length ≤ wire.size := within (i + 1) next
    have valueLen : (d.readReg64 .x11).toNat = value.length := by
      change ((pairDispatchState base prepared).readReg64 .x11).toNat = _
      rw [dValue.2, BitVec.toNat_ofNat]
      have b : wire.size < 2 ^ 64 := after.input.countWord.1
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨_, invalidId, secp, width⟩ := requiredFieldCases (s := d) after.input
      dKey.1 valueFit dKeyAddr (dValue.1.trans (congrArg (· + _) wirePtr)) dKeyLength valueLen
    have valItem := wireRowBytes_item (wire := wire) valueIndex bytes
    intro rejected
    have field := rejected.2
    rcases field with badId | badSecp
    · obtain ⟨keyId, wrongValue⟩ := invalidId.mp badId
      have right := idCorrect keyId
      rw [valItem, Item.bytes.injEq] at right
      exact wrongValue right
    · have right := secpCorrect (secp.mp badSecp.1)
      obtain ⟨correctKey, valueAt, valueSize⟩ := right
      rw [valItem, Item.bytes.injEq] at valueAt
      exact badSecp.2 (width.mpr ((rowBytesLength valueFit).symm.trans
        ((congrArg ByteArray.size valueAt).trans valueSize)))
  · intro rejected
    have string := rejected.1
    rw [lane.kind, if_neg bytes] at string
    exact (by decide : (2#64) ≠ 1#64) string

def recordRequiredMask (pairs : List (ByteArray × Item)) : BitVec 64 :=
  pairs.foldr (fun p mask => requiredPairMask p.1 p.2 ||| mask) 0

def recordPublishedKey (initial : List UInt8) (pairs : List (ByteArray × Item)) : List UInt8 :=
  pairs.foldl (fun before p => publishPairKey before p.1 p.2) initial

theorem PairScanResult.requiredPairEffects {base target encoded table out stack off wire rows s t n}
    (loan : PairLoan base target encoded table out stack)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (run : PairScanResult base (PairInvariant base target encoded table out stack off wire rows) s n t)
    (auth : t.pc = base + 0x3c8) {pairs}
    (read : readPairs ((childIndices rows (s.readReg64 .x25).toNat rows.size).map (itemAt rows wire)) =
      .ok pairs) :
    t.readReg64 .x28 = s.readReg64 .x28 ||| recordRequiredMask pairs ∧
      publishedKeyBytes t.mem out.base = recordPublishedKey (publishedKeyBytes s.mem out.base) pairs := by
  obtain ⟨wf, _⟩ := Discv5.RLPDecode.canonical_table parsed
  have within := decode_rowsWithin parsed
  have distinct {x : BitVec 64} (h : x ≠ 0x3c8#64) : base + x ≠ base + 0x3c8 := by
    intro same
    have shifted : base + x - base = base + 0x3c8#64 - base := congrArg (· - base) same
    rw [BitVec.add_comm base x, BitVec.add_sub_cancel,
      BitVec.add_comm base 0x3c8#64, BitVec.add_sub_cancel] at shifted
    exact h shifted
  induction run generalizing pairs with
  | @stop start final inv iteration _ =>
    cases iteration with
    | exhausted _ done equal =>
      have count : rows.size < 2^64 := inv.memory.items.1.2.2.2.2.2.1
      rw [inv.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt count] at done
      rw [childIndices, if_neg (Nat.not_lt.mpr done)] at read
      change Except.ok (ε := EthLib.Networking.Enr.EnrError) [] = .ok pairs at read
      cases read
      cases equal
      simp [recordRequiredMask, recordPublishedKey, pairBoundary]
    | keyRejected _ _ _ pc => exact (distinct (x := 0x494#64) (by decide) (pc.symm.trans auth)).elim
    | valueMissing _ _ _ _ pc => exact (distinct (x := 0x494#64) (by decide) (pc.symm.trans auth)).elim
    | valueProcessed prepared _ _ _ _ _ effects =>
      by_cases rejected : pairContinuedRejected base prepared
      · have pc : final.pc = base + 0x494 := by simpa only [if_pos rejected] using effects.pc
        exact (distinct (x := 0x494#64) (by decide) (pc.symm.trans auth)).elim
      · have pc : final.pc = base + 0x12c := by simpa only [if_neg rejected] using effects.pc
        exact (distinct (x := 0x12c#64) (by decide) (pc.symm.trans auth)).elim
  | @next start prepared middle final k inv advanced _ ih =>
    let i := (start.readReg64 .x25).toNat
    have count : rows.size < 2^64 := inv.memory.items.1.2.2.2.2.2.1
    have active : i < rows.size := by
      have active := advanced.1
      rwa [inv.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt count] at active
    have next := pairValueIndex_ofTable inv.memory.items inv.count active advanced.2.2.1
    change i + 1 < rows.size at next
    have current := currentPairTableRow inv.memory.items inv.memory.tableRead inv.atTable active
    have tag := advanced.2.1.1
    have kind : (recordAt rows i).kind = .bytes := by
      change i < rows.size at active
      have rowEq : recordAt rows i = rows[i] := by
        simp only [recordAt, Array.getElem?_eq_getElem active, Option.getD_some]
      have tagRead := current.kind
      change start.mem.read64 (pairKeyRow start) = (if rows[i].kind = .bytes then 1 else 2) at tagRead
      rw [← rowEq, tag] at tagRead
      by_contra no
      rw [if_neg no] at tagRead
      exact (by decide : (1 : BitVec 64) ≠ 2) tagRead
    have keyItems := (wf.record i active).2.2
    rw [kind] at keyItems
    have valueItems := (wf.record (i + 1) next).1
    have ⟨cursor, _, _, _⟩ := canonicalPairCursor loan wf inv advanced
    have ⟨mask, published⟩ := requiredPairAdvance loan within inv advanced
    change readPairs ((childIndices rows i rows.size).map (itemAt rows wire)) = .ok pairs at read
    rw [childIndices, if_pos active, keyItems.1, Nat.max_self, childIndices, if_pos next,
      Nat.max_eq_right (by omega : 1 ≤ (recordAt rows (i + 1)).items)] at read
    change readPairs (itemAt rows wire i :: itemAt rows wire (i + 1) ::
      (childIndices rows (i + 1 + (recordAt rows (i + 1)).items) rows.size).map (itemAt rows wire)) = .ok pairs at read
    rw [wireRowBytes_item active kind, readPairs, ← cursor] at read
    cases readTail : readPairs
        ((childIndices rows (middle.readReg64 .x25).toNat rows.size).map (itemAt rows wire)) with
    | error error => simp [readTail, bind, Except.bind] at read
    | ok tail =>
      simp only [readTail, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at read
      obtain ⟨tailMask, tailKey⟩ := ih auth readTail
      constructor
      · rw [← read, tailMask, mask]
        simp only [recordRequiredMask, List.foldr_cons, BitVec.or_assoc, i]
      · rw [← read, tailKey, published]
        rfl

end Discv5.ENRDecode.ARM64
