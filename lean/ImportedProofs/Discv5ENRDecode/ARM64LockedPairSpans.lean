import ImportedProofs.Discv5ENRDecode.ARM64PairTail
import ImportedProofs.Discv5ENRDecode.CanonicalRowIntervals
import ImportedProofs.Discv5ENRDecode.CanonicalRecord
import Proofs.Discv5RLPHeaderEthLib

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Rlp.Reference
open EthLib.Serialization.Rlp
open EthLib.Networking.Enr (Enr flatten)

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

private theorem listHeaderSize_locked {len : Nat} {header : ByteArray}
    (fits : len < 2 ^ 64) (encoded : lengthPrefix .list len = .ok header) :
    listHeaderSize (BitVec.ofNat 64 len) = header.size := by
  have word : (BitVec.ofNat 64 len).toNat = len := by
    exact (BitVec.toNat_ofNat len 64).trans (Nat.mod_eq_of_lt fits)
  unfold listHeaderSize
  rw [word]
  unfold lengthPrefix at encoded
  by_cases short : len < 56
  · rw [if_pos (by omega)]
    rw [if_pos short] at encoded
    rw [← Except.ok.inj encoded]
    rfl
  · rw [if_neg (by omega), if_pos fits] at encoded
    rw [if_neg (by omega), ← Except.ok.inj encoded]
    have eq := Discv5.RLPHeader.lengthBytes_eq_ethlib (BitVec.ofNat 64 len)
    unfold Discv5.RLPHeader.lengthBytes at eq
    rw [word] at eq
    rw [ByteArray.size_append]
    change 1 + (Discv5.LogDistance.bitLength (BitVec.ofNat 64 len) + 7) / 8 =
      1 + (EthLib.Base.ByteOrder.toBE _ _).toArray.size
    rw [Vector.size_toArray, eq]

private theorem AdjacentIntervals.ordered {start stop es} (wire : AdjacentIntervals start stop es) :
    start ≤ stop := by
  induction wire <;> omega

private theorem AdjacentIntervals.uncons {start stop e rest} (order : AdjacentIntervals start stop (e :: rest)) :
    e.first = start ∧ start < e.stop ∧ AdjacentIntervals e.stop stop rest := by
  cases order with
  | next _ first progress remaining => exact ⟨first, progress, remaining⟩

private theorem rowSpanBytes {rows : Array Record} {wire : ByteArray} {e : RowInterval} {data : ByteArray}
    (valid : e.Decodes wire rows) (item : itemAt rows wire e.row = .bytes data)
    (fits : e.stop ≤ wire.size) :
    (recordAt rows e.row).kind = .bytes ∧ (recordAt rows e.row).length = data.size := by
  let r := recordAt rows e.row
  have kind : r.kind = .bytes := by
    have row := valid.1
    rw [itemAt, dif_pos row] at item
    cases tag : r.kind with
    | bytes => rfl
    | list =>
      change (match r.kind with | .bytes => _ | .list => _) = _ at item
      rw [tag] at item
      contradiction
  obtain ⟨_, endAt, _, decoded⟩ := valid
  change (match r.kind with | .bytes => _ | .list => _) at decoded
  rw [kind, item] at decoded
  have sz := congrArg ByteArray.size (Item.bytes.inj decoded)
  rw [ByteArray.size_extract, Nat.min_eq_left fits] at sz
  change data.size = e.stop - r.offset at sz
  exact ⟨kind, by change r.length = data.size; change r.offset + r.length = e.stop at endAt; omega⟩

private theorem rowSpanList {rows : Array Record} {wire : ByteArray} {e : RowInterval} {contents : List Item}
    (valid : e.Decodes wire rows) (item : itemAt rows wire e.row = .list contents)
    (fits : e.stop ≤ wire.size) (bounded : wire.size ≤ 300) :
    (recordAt rows e.row).kind = .list ∧
      (recordAt rows e.row).offset = e.first + listHeaderSize (BitVec.ofNat 64 (recordAt rows e.row).length) := by
  let r := recordAt rows e.row
  obtain ⟨inside, endAt, _, decoded⟩ := valid
  have kind : r.kind = .list := by
    rw [itemAt, dif_pos inside] at item
    change (match r.kind with | .bytes => _ | .list => _) = _ at item
    cases tag : r.kind with
    | bytes => rw [tag] at item; contradiction
    | list => rfl
  change (match r.kind with | .bytes => _ | .list => _) at decoded
  rw [kind] at decoded
  obtain ⟨before, encoded⟩ := decoded
  change r.offset + r.length = e.stop at endAt
  change e.first < r.offset at before
  change lengthPrefix .list r.length = .ok (wire.extract e.first r.offset) at encoded
  have header := listHeaderSize_locked (by omega) encoded
  rw [ByteArray.size_extract, Nat.min_eq_left (by omega : r.offset ≤ wire.size)] at header
  exact ⟨kind, by change r.offset = _; change _ = e.first + listHeaderSize (BitVec.ofNat 64 r.length); omega⟩

private def spanForRows (key : Record) (start stop : Nat) : Item → PairSpan
  | .bytes data => ⟨key.offset, key.length, stop - data.size, data.size, 1⟩
  | .list _ => ⟨key.offset, key.length, start, stop - start, 2⟩

private theorem truncateWord (n : Nat) : (BitVec.ofNat 64 n).truncate 32 = BitVec.ofNat 32 n := by
  apply BitVec.eq_of_toNat_eq
  change (n % 2 ^ 64) % 2 ^ 32 = n % 2 ^ 32
  exact Nat.mod_mod_of_dvd n (by decide)

def SpanWords (m : Memory) (out : BitVec 64) (offset : Nat) (span : PairSpan) : Prop :=
  PairSpanWords m (out + BitVec.ofNat 64 (136 + 24 * offset))
    (BitVec.ofNat 32 span.keyOffset) (BitVec.ofNat 32 span.keyLength)
    (BitVec.ofNat 32 span.valueOffset) (BitVec.ofNat 32 span.valueLength) (BitVec.ofNat 32 span.valueKind)

private theorem PairOutputRows.exactSpans {out : BitVec 64} {m : Memory} {wire : ByteArray}
    {rows : Array Record} (bounded : wire.size ≤ 300) {finish : Nat} (fits : finish ≤ wire.size)
    {es : List RowInterval} {num count start : Nat} {pairs : List (ByteArray × Item)}
    (extents : AdjacentIntervals start finish es) (each : ∀ e ∈ es, e.Decodes wire rows)
    (items : es.map (fun e => itemAt rows wire e.row) = flatten pairs)
    (slots : PairOutputRows out m rows num (es.map RowInterval.row) count) :
    ∃ spans, pairSpans pairs start = .ok spans ∧ spans.length = count ∧
      ∀ k (hi : k < spans.length), SpanWords m out (num + k) spans[k] := by
  induction pairs generalizing es start num count with
  | nil =>
    simp only [flatten, List.map_eq_nil_iff] at items
    subst es
    cases slots with
    | done => exact ⟨[], rfl, rfl, by simp⟩
  | cons pair tail ih =>
    obtain ⟨key, value⟩ := pair
    cases extents with
    | empty => simp [flatten] at items
    | @next start mid ne keyE atKey keyProgress remaining =>
      cases remaining with
      | empty => simp [flatten] at items
      | @next mid finish es valueE atValue valueProgress rest =>
        simp only [List.map_cons, flatten, List.cons.injEq] at items
        obtain ⟨keyItem, valueItem, restItems⟩ := items
        have keyFit : keyE.stop ≤ wire.size := by have := AdjacentIntervals.ordered rest; omega
        have valueFit : valueE.stop ≤ wire.size := (AdjacentIntervals.ordered rest).trans fits
        have keyValid := each keyE (by simp)
        have valueValid := each valueE (by simp)
        obtain ⟨keyKind, keyWidth⟩ := rowSpanBytes keyValid keyItem keyFit
        let kr := recordAt rows keyE.row
        let vr := recordAt rows valueE.row
        have keyEnd : kr.offset + kr.length = keyE.stop := keyValid.2.1
        have valueEnd : vr.offset + vr.length = valueE.stop := valueValid.2.1
        have keyEncoded := keyValid.2.2.1
        have valueEncoded := valueValid.2.2.1
        rw [keyItem] at keyEncoded
        rw [valueItem] at valueEncoded
        rw [List.map_cons, List.map_cons] at slots
        cases slots with
        | @next _ _ _ n _ first restSlots =>
          obtain ⟨spans, calculated, spanCount, words⟩ := ih rest
            (fun e member => each e (by simp [member])) restItems restSlots
          have keyStop : start + (wire.extract keyE.first keyE.stop).size = keyE.stop := by
            rw [ByteArray.size_extract, Nat.min_eq_left keyFit]
            omega
          have valueStop : keyE.stop + (wire.extract valueE.first valueE.stop).size = valueE.stop := by
            rw [ByteArray.size_extract, Nat.min_eq_left valueFit]
            omega
          let span := spanForRows kr keyE.stop valueE.stop value
          refine ⟨span :: spans, ?_, by simp only [List.length_cons, spanCount], ?_⟩
          · simp only [pairSpans, keyEncoded, valueEncoded, bind, Except.bind, keyStop, valueStop,
              calculated, pure, Except.pure, span]
            have off : keyE.stop - key.size = kr.offset := by change kr.length = key.size at keyWidth; omega
            have len : (wire.extract valueE.first valueE.stop).size = valueE.stop - keyE.stop := by
              rw [ByteArray.size_extract, Nat.min_eq_left valueFit, atValue]
            rw [off, len]
            cases value <;> simp [spanForRows, keyWidth, kr]
          · intro k hi
            cases k with
            | succ k =>
              have next := words k (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi)
              simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1] using next
            | zero =>
              simp only [Nat.add_zero, List.getElem_cons_zero]
              cases value with
              | bytes data =>
                obtain ⟨kind, length⟩ := rowSpanBytes valueValid valueItem valueFit
                have off : valueE.stop - (recordAt rows valueE.row).length = (recordAt rows valueE.row).offset := by
                  change valueE.stop - vr.length = vr.offset; omega
                change vr.length = data.size at length
                simpa [SpanWords, span, spanForRows, ← length, off, pairRowWords, rowValueFields, kind,
                  truncateWord, kr, vr] using first
              | list contents =>
                obtain ⟨kind, header⟩ := rowSpanList valueValid valueItem valueFit bounded
                change vr.offset = valueE.first + listHeaderSize (BitVec.ofNat 64 vr.length) at header
                have offset := congrArg (BitVec.ofNat 64) header
                rw [atValue, BitVec.ofNat_add] at offset
                have width : vr.length + listHeaderSize (BitVec.ofNat 64 vr.length) = valueE.stop - keyE.stop := by
                  rw [atValue] at header
                  change vr.offset = _ at header
                  omega
                have startAt : BitVec.ofNat 64 vr.offset - BitVec.ofNat 64 (listHeaderSize (BitVec.ofNat 64 vr.length)) =
                    BitVec.ofNat 64 keyE.stop := by
                  rw [offset, BitVec.add_sub_cancel]
                have widthAt : BitVec.ofNat 64 vr.length + BitVec.ofNat 64 (listHeaderSize (BitVec.ofNat 64 vr.length)) =
                    BitVec.ofNat 64 (valueE.stop - keyE.stop) := by rw [← BitVec.ofNat_add, width]
                simp only [pairRowWords, rowValueFields, kind] at first
                change PairSpanWords m _ _ _ ((BitVec.ofNat 64 vr.offset -
                  BitVec.ofNat 64 (listHeaderSize (BitVec.ofNat 64 vr.length))).truncate 32)
                  ((BitVec.ofNat 64 vr.length + BitVec.ofNat 64 (listHeaderSize (BitVec.ofNat 64 vr.length))).truncate 32) _ at first
                rw [startAt, widthAt] at first
                simpa [SpanWords, span, spanForRows, truncateWord, kr] using first

theorem PairOutputRows.lockedSpans {out : BitVec 64} {m : Memory} {wire : ByteArray}
    {rows : Array Record} {record : Enr}
    (bounded : wire.size ≤ 300) (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (good : acceptedPrefix wire rows) (decoded : EthLib.Networking.Enr.decode wire = .ok record)
    (slots : PairOutputRows out m rows 0 (childIndices rows 3 rows.size) record.pairs.length) :
    ∃ spans, recordSpans record = .ok spans ∧ spans.length = record.pairs.length ∧
      ∀ k (hi : k < spans.length), SpanWords m out k spans[k] := by
  obtain ⟨wf, rootDecode⟩ := Discv5.RLPDecode.canonical_table parsed
  obtain ⟨rootList, ⟨first, sigBytes, sigSize⟩, seqShape⟩ := good
  have second := seqShape.1.1
  have sigRow := (wf.record 1 first).2.2
  have seqRow := (wf.record 2 second).2.2
  rw [sigBytes] at sigRow
  rw [seqShape.1.2] at seqRow
  obtain ⟨rev, rootEnd, header, forest⟩ := decoded_wireForest bounded parsed rootList
  obtain ⟨items, itemForest, indices, each, body⟩ := forest.decoded
  have order := forest.intervalOrder
  have values := itemForest.values
  rw [← indices, List.map_map] at values
  obtain ⟨_, shape⟩ := decodedRecordShape decoded
  rw [rootDecode, itemAt.eq_def, dif_pos wf.nonempty] at shape
  simp only [rootList, List.map_subtype, List.unattach_attach, childrenOf, wf.root, Nat.zero_add,
    Except.ok.injEq, Item.list.injEq] at shape
  rw [childIndices, if_pos first, sigRow.1, Nat.max_self] at shape indices
  have childStart : 1 + 1 = 2 := rfl
  rw [childStart, childIndices, if_pos second, seqRow.1, Nat.max_self] at shape indices
  have childTail : 2 + 1 = 3 := rfl
  rw [childTail] at shape indices
  have fromRows : rev.reverse.map (fun e => itemAt rows wire e.row) =
      .bytes record.signature :: Codec.toItem record.seq :: flatten record.pairs := by
    change rev.reverse.map (itemAt rows wire ∘ RowInterval.row) = _
    rw [← List.map_map, indices]
    exact shape
  rw [← values] at body
  change joinEncodings (rev.reverse.map (fun e => itemAt rows wire e.row)) = _ at body
  rw [fromRows] at body
  have allFit : (recordAt rows 0).offset ≤ wire.size := by omega
  have rootLen : (wire.extract (recordAt rows 0).offset wire.size).size = (recordAt rows 0).length := by
    rw [ByteArray.size_extract, Nat.min_self]
    omega
  have headerWidth : (wire.extract 0 (recordAt rows 0).offset).size = (recordAt rows 0).offset := by
    rw [ByteArray.size_extract, Nat.min_eq_left allFit, Nat.sub_zero]
  generalize measure : rev.reverse = forward at indices order fromRows
  have forwardEach : ∀ e ∈ forward, e.Decodes wire rows := by
    rw [← measure]
    simp only [List.mem_reverse]
    exact each
  cases forward with
  | nil => simp at fromRows
  | cons sigE tail =>
    cases tail with
    | nil => simp at fromRows
    | cons seqE tail =>
      obtain ⟨sigAt, sigProgress, remaining⟩ := AdjacentIntervals.uncons order
      obtain ⟨seqAt, seqProgress, restOrder⟩ := AdjacentIntervals.uncons remaining
      simp only [List.map_cons, List.cons.injEq] at fromRows indices
      obtain ⟨sigItem, seqItem, pairItems⟩ := fromRows
      have sigEncoding := (forwardEach sigE (by simp)).2.2.1
      have seqEncoding := (forwardEach seqE (by simp)).2.2.1
      rw [sigItem] at sigEncoding
      rw [seqItem] at seqEncoding
      have seqFit : seqE.stop ≤ wire.size := AdjacentIntervals.ordered restOrder
      have sigFit : sigE.stop ≤ wire.size := Nat.le_trans (Nat.le_of_lt seqProgress) seqFit
      have startOfPairs : (recordAt rows 0).offset + (wire.extract sigE.first sigE.stop).size +
          (wire.extract seqE.first seqE.stop).size = seqE.stop := by
        rw [ByteArray.size_extract, ByteArray.size_extract, Nat.min_eq_left sigFit, Nat.min_eq_left seqFit]
        omega
      rw [← indices.2.2] at slots
      obtain ⟨spans, published, count, words⟩ := slots.exactSpans bounded (Nat.le_refl _) restOrder
        (fun e member => forwardEach e (by simp [member])) pairItems
      refine ⟨spans, ?_, count, ?_⟩
      · simp only [recordSpans, body, bind, Except.bind, rootLen, header, sigEncoding, seqEncoding, headerWidth,
          startOfPairs]
        exact published
      · intro k hk
        simpa only [Nat.zero_add] using words k hk

open Discv5.Copy.ARM64 (readBytes readBytes_append readBytes_length)
open Discv5.ENREndpoint.ARM64 (word32Bytes)

private theorem littleEndianByte (n i : Nat) (lane : i = 0 ∨ i = 8 ∨ i = 16 ∨ i = 24) :
    (UInt8.ofNat (n / 2 ^ i)).toBitVec = (BitVec.ofNat 32 n).extractLsb' i 8 := by
  apply BitVec.eq_of_toNat_eq
  change n / 2 ^ i % 2 ^ 8 = ((n % 2 ^ 32) >>> i) % 2 ^ 8
  rw [Nat.shiftRight_eq_div_pow]
  rcases lane with rfl | rfl | rfl | rfl <;> omega

private theorem littleEndian_word32 (n : Nat) :
    (littleEndian 4 n).map UInt8.toBitVec = word32Bytes (BitVec.ofNat 32 n) := by
  change [(UInt8.ofNat (n / 2 ^ 0)).toBitVec, (UInt8.ofNat (n / 2 ^ 8)).toBitVec,
    (UInt8.ofNat (n / 2 ^ 16)).toBitVec, (UInt8.ofNat (n / 2 ^ 24)).toBitVec] = _
  rw [littleEndianByte n 0 (Or.inl rfl), littleEndianByte n 8 (Or.inr (Or.inl rfl)),
    littleEndianByte n 16 (Or.inr (Or.inr (Or.inl rfl))), littleEndianByte n 24 (Or.inr (Or.inr (Or.inr rfl)))]
  rfl

theorem SpanWords.published {m : Memory} {out : BitVec 64} {offset : Nat} {span : PairSpan}
    (words : SpanWords m out offset span)
    (reserved : let base := out + BitVec.ofNat 64 (136 + 24 * offset)
      ∀ i < 4, m.read8 (base + BitVec.ofNat 64 (20 + i)) = 0#8) :
    readBytes m (out + BitVec.ofNat 64 (136 + 24 * offset)) 24 = span.publish.map UInt8.toBitVec := by
  let base := out + BitVec.ofNat 64 (136 + 24 * offset)
  obtain ⟨key, keyLen, val, valLen, kind⟩ := words
  have readReserved : readBytes m (base + 20#64) 4 = word32Bytes 0#32 := by
    have addr (i : Nat) : base + BitVec.ofNat 64 20 + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (20 + i) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    have b := reserved 1 (by decide)
    have c := reserved 2 (by decide)
    have d := reserved 3 (by decide)
    simp only [readBytes, word32Bytes]
    have bAt : base + 20#64 + 1#64 = base + BitVec.ofNat 64 21 := addr 1
    have cAt : base + 20#64 + 1#64 + 1#64 = base + BitVec.ofNat 64 22 := by
      rw [BitVec.add_assoc]; exact addr 2
    have dAt : base + 20#64 + 1#64 + 1#64 + 1#64 = base + BitVec.ofNat 64 23 := by
      rw [BitVec.add_assoc, BitVec.add_assoc]; exact addr 3
    change [_, m.read8 (base + 20#64 + 1#64), m.read8 (base + 20#64 + 1#64 + 1#64),
      m.read8 (base + 20#64 + 1#64 + 1#64 + 1#64)] = _
    change m.read8 (base + 21#64) = 0#8 at b
    change m.read8 (base + 22#64) = 0#8 at c
    change m.read8 (base + 23#64) = 0#8 at d
    rw [dAt, cAt, bAt, b, c, d]
    rw [show base + 20#64 = base + BitVec.ofNat 64 (20 + 0) from rfl, reserved 0 (by decide)]
    rfl
  change readBytes m base 24 = _
  rw [show 24 = 4 + (4 + (4 + (4 + (4 + 4)))) from rfl]
  simp only [readBytes_append, BitVec.add_assoc, ← BitVec.ofNat_add]
  change readBytes m base 4 ++ (readBytes m (base + 4#64) 4 ++
    (readBytes m (base + 8#64) 4 ++ (readBytes m (base + 12#64) 4 ++
    (readBytes m (base + 16#64) 4 ++ readBytes m (base + 20#64) 4)))) = _
  rw [key, keyLen, val, valLen, kind, readReserved]
  simp only [PairSpan.publish, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_append, littleEndian_word32]

structure PublishedLockedPairTail (base : BitVec 64) (m : Memory) (record : Enr) : Prop where
  countFits : record.pairs.length ≤ 128
  used : ∃ spans, recordSpans record = .ok spans ∧ spans.length = record.pairs.length ∧
    ∀ k (hi : k < spans.length), readBytes m (base + BitVec.ofNat 64 (136 + 24 * k)) 24 =
      spans[k].publish.map UInt8.toBitVec
  unused : ∀ i, 136 + 24 * record.pairs.length ≤ i → i < 3208 →
    m.read8 (base + BitVec.ofNat 64 i) = 0#8

theorem ParserContinuation.completedLockedPairTail {base target encoded table out stack off wire returned s} {final : State}
    (loan : PairLoan base target encoded table out stack)
    (cont : ParserContinuation base target encoded table out stack off wire returned s)
    (authPC : s.pc = base + 0x3c8) (bounded : wire.size ≤ 300)
    (isolation : AuthenticationIsolation encoded table out s)
    (zero : ∀ i < 3208, returned.mem.read8 (out.base + BitVec.ofNat 64 i) = 0#8)
    (frame : ∀ a, ¬ AuthenticationWrites s a → final.mem.cells a = s.mem.cells a)
    {capacity : Nat} {checked : CheckedRecord} (success : reference capacity wire = .checked checked) :
    PublishedLockedPairTail out.base final.mem checked.record := by
  have decoded := reference_checked_record success
  obtain ⟨record, rows, parsed, good, _, _, count, _, _, _, candidate⟩ := cont.lockedRecord loan authPC bounded
  obtain ⟨actualRows, actual, tail⟩ := cont.completedPairTail loan authPC bounded isolation zero frame success
  rw [parsed] at actual
  have sameRows := Except.ok.inj actual
  subst actualRows
  rw [decoded] at candidate
  have same : checked.record = record := by
    split at candidate
    · exact Except.ok.inj candidate
    · contradiction
  have fits := cont.authenticationPairCount loan authPC
  rw [← count, ← same] at fits
  obtain ⟨spans, computed, spanCount, words⟩ := tail.spans.lockedSpans bounded parsed good decoded
  refine ⟨fits, ⟨spans, computed, spanCount, ?_⟩, tail.unused⟩
  intro k hi
  apply (words k hi).published
  dsimp only
  intro (i : Nat) iFit
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact tail.reserved k (by omega) (20 + i) (by omega) (by omega)

end Discv5.ENRDecode.ARM64
