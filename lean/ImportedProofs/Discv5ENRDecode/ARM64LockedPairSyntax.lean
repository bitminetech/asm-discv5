import ImportedProofs.Discv5ENRDecode.ScalarPin
import ImportedProofs.Discv5ENRDecode.ARM64RequiredFieldBytes
import ImportedProofs.Discv5ENRDecode.ARM64ParserContinuation

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Rlp.Reference
open EthLib.Base
open EthLib.Serialization.Rlp (Item Codec RlpError decode)
open EthLib.Networking.Enr (Enr readPairs checkKeys KEY_ID MAX_RECORD_SIZE)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem sequence_ofTable {wire rows}
    (wf : WellFormed rows wire) (shape : sequenceShape wire rows) :
    (Codec.ofItem (itemAt rows wire 2) : Except RlpError UInt64) =
      .ok (UInt64.ofNat (tableSequenceNumber wire rows)) := by
  obtain ⟨⟨inside, kind⟩, width, canonical⟩ := shape
  let row := recordAt rows 2
  let data := wireRowBytes wire row
  have fields := (wf.record 2 inside).2.2
  rw [kind] at fields
  have fit : row.offset + row.length ≤ wire.size := fields.2
  have len : data.size = row.length := by
    unfold data wireRowBytes
    rw [ByteArray.size_extract, Nat.min_eq_left fit, Nat.add_sub_cancel_left]
  have bytes : data.data.toList = (List.range row.length).map (fun i => wire.data[row.offset + i]!) := by
    apply List.ext_getElem
    · simp only [Array.length_toList, List.length_map, List.length_range]
      exact len
    · intro i withinData _
      have byteFit : i < data.size := by simpa only [Array.length_toList] using withinData
      have rel : i < row.length := len ▸ byteFit
      have wireFit : row.offset + i < wire.data.size := by change row.offset + i < wire.size; omega
      simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
      rw [getElem!_pos wire.data (row.offset + i) wireFit]
      exact ByteArray.getElem_extract byteFit
  have leading : data.data.toList.head? ≠ some (0 : UInt8) := by
    intro equal
    rw [List.head?_eq_getElem?, bytes, List.getElem?_map] at equal
    rcases canonical with empty | nonzero
    · change row.length = 0 at empty
      simp [empty] at equal
    · by_cases none : row.length = 0
      · simp [none] at equal
      · rw [List.getElem?_eq_getElem (by simp only [List.length_range]; omega),
          List.getElem_range] at equal
        exact nonzero (Option.some.inj (by simpa only [Nat.add_zero, Option.map_some] using equal))
  have below := ByteOrder.ofBE_lt data.data.toList
  rw [Array.length_toList] at below
  change ByteOrder.ofBE data.data.toList < 256 ^ data.size at below
  rw [len] at below
  have power : 256 ^ row.length ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) width
  have word : ByteOrder.ofBE data.data.toList < 2 ^ 64 :=
    Nat.lt_of_lt_of_le below (power.trans_eq (by decide))
  have rowValue : tableSequenceNumber wire rows = ByteOrder.ofBE data.data.toList := by
    unfold tableSequenceNumber
    rw [bytes,load_eq_ofBE]
  rw [wireRowBytes_item inside kind, rowValue]
  change (do return UInt64.ofNat (← (Item.bytes data).toScalarBelow 64)) = .ok _
  simp only [Item.toScalarBelow, scalar_bytes, if_neg leading, bind, Except.bind,
    if_pos word, pure, Except.pure]

theorem ParserContinuation.lockedSyntax {base target encoded table out stack off wire returned t}
    (loan : PairLoan base target encoded table out stack)
    (cont : ParserContinuation base target encoded table out stack off wire returned t)
    (auth : t.pc = base + 0x3c8) :
    ∃ signature seq items pairs,
      signature.size = 64 ∧
      decode wire = .ok (.list (.bytes signature :: seq :: items)) ∧
      readPairs items = .ok pairs ∧ checkKeys pairs = .ok () ∧
      pairs.length = (t.readReg64 .x27).toNat ∧
      t.readReg64 .x28 = recordRequiredMask pairs ∧
      (∃ initial, publishedKeyBytes t.mem out.base = recordPublishedKey initial pairs) ∧
      ∃ rows, Discv5.RLPDecode.reference .enr wire = .ok rows ∧ acceptedPrefix wire rows ∧
        (Codec.ofItem seq : Except RlpError UInt64) =
          .ok (UInt64.ofNat (tableSequenceNumber wire rows)) := by
  have excludes : base + 0x3c8 ≠ base + 0x494 := by
    intro same
    have shifted : (base + 0x3c8#64) - base = (base + 0x494#64) - base := congrArg (· - base) same
    rw [BitVec.add_comm base 0x3c8#64, BitVec.add_sub_cancel,
      BitVec.add_comm base 0x494#64, BitVec.add_sub_cancel] at shifted
    exact (by decide : (0x3c8#64) ≠ 0x494#64) shifted
  cases cont with
  | malformed _ _ pc => exact (excludes (auth.symm.trans pc)).elim
  | «prefix» _ _ _ pc => exact (excludes (auth.symm.trans pc)).elim
  | pairs rows start n parsed good _ cursor sentinel zeroCount zeroMask _ _ _ scan =>
    obtain ⟨wf, tree⟩ := Discv5.RLPDecode.canonical_table parsed
    obtain ⟨rootList, ⟨first, sigBytes, sigSize⟩, seqShape⟩ := good
    have second := seqShape.1.1
    have one := (wf.record 1 first).2.2
    have two := (wf.record 2 second).2.2
    rw [sigBytes] at one
    rw [seqShape.1.2] at two
    have run := scan.canonicalPairs loan parsed auth none sentinel (by simp)
    rw [cursor] at run
    change CanonicalPairs wire rows none (childIndices rows 3 rows.size) n at run
    obtain ⟨pairs, read, count, check, _⟩ := run.read
    let signature := wireRowBytes wire (recordAt rows 1)
    have size : signature.size = 64 := by
      unfold signature wireRowBytes
      rw [ByteArray.size_extract, Nat.min_eq_left one.2, Nat.add_sub_cancel_left, sigSize]
    have items : decode wire = .ok (.list (.bytes signature :: itemAt rows wire 2 ::
        (childIndices rows 3 rows.size).map (itemAt rows wire))) := by
      rw [tree, itemAt.eq_def, dif_pos wf.nonempty]
      simp only [rootList, List.map_subtype, List.unattach_attach, childrenOf, wf.root, Nat.zero_add]
      rw [childIndices, if_pos first, one.1, Nat.max_self]
      change Except.ok (Item.list ((itemAt rows wire 1) :: _)) = _
      rw [wireRowBytes_item first sigBytes, childIndices, if_pos second, two.1, Nat.max_self]
      rfl
    have startRead : readPairs ((childIndices rows (start.readReg64 .x25).toNat rows.size).map
        (itemAt rows wire)) = .ok pairs := by
      rw [cursor]
      exact read
    obtain ⟨mask, keyBytes⟩ := scan.requiredPairEffects loan parsed auth startRead
    rw [zeroMask] at mask
    change t.readReg64 .x28 = 0#64 ||| recordRequiredMask pairs at mask
    rw [BitVec.zero_or] at mask
    refine ⟨signature, itemAt rows wire 2, _, pairs, size, items, read, check, ?_, mask, ⟨_, keyBytes⟩,
      rows, parsed, ⟨rootList, ⟨first, sigBytes, sigSize⟩, seqShape⟩, sequence_ofTable wf seqShape⟩
    rw [scan.authCount auth, zeroCount]
    change pairs.length = 0 + n
    rw [Nat.zero_add]
    exact count

theorem ParserContinuation.lockedRecord {base target encoded table out stack off wire returned t}
    (loan : PairLoan base target encoded table out stack)
    (cont : ParserContinuation base target encoded table out stack off wire returned t)
    (auth : t.pc = base + 0x3c8) (bounded : wire.size ≤ 300) :
    ∃ record : Enr, ∃ rows,
      Discv5.RLPDecode.reference .enr wire = .ok rows ∧ acceptedPrefix wire rows ∧
      record.signature.size = 64 ∧
      record.seq = UInt64.ofNat (tableSequenceNumber wire rows) ∧
      record.pairs.length = (t.readReg64 .x27).toNat ∧
      checkKeys record.pairs = .ok () ∧
      t.readReg64 .x28 = recordRequiredMask record.pairs ∧
      (∃ initial, publishedKeyBytes t.mem out.base = recordPublishedKey initial record.pairs) ∧
      EthLib.Networking.Enr.decode wire =
        (if record.pairs.any (·.1 = KEY_ID) then .ok record else .error .missingId) := by
  obtain ⟨signature, item, rest, pairs, size, rlp, read, check, count, mask, keyBytes, rows, parsed, good, seq⟩ :=
    cont.lockedSyntax loan auth
  let record : Enr := ⟨signature, UInt64.ofNat (tableSequenceNumber wire rows), pairs⟩
  refine ⟨record, rows, parsed, good, size, rfl, count, check, mask, keyBytes, ?_⟩
  have fits : ¬ MAX_RECORD_SIZE < wire.size := Nat.not_lt.mpr bounded
  unfold EthLib.Networking.Enr.decode
  simp only [fits, if_false, bind, Except.bind, rlp, Except.mapError, seq, read, check, record,
    pure, Except.pure]

end Discv5.ENRDecode.ARM64
