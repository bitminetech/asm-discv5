import ImportedProofs.Discv5ENRDecode.ARM64LockedPrefixRejection
import ImportedProofs.Discv5ENRDecode.ARM64LockedRequiredFields

namespace Discv5.ENRDecode.ARM64

open Arm64 Image Rlp.Reference
open EthLib.Networking.Enr (Enr KEY_ID flatten keyLt)
open EthLib.Serialization.Rlp (Item)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private theorem wirePairAt {wire rows i} {pairs : List (ByteArray × Item)}
    (wf : WellFormed rows wire) (active : i < rows.size)
    (view : (childIndices rows i rows.size).map (itemAt rows wire) = flatten pairs) :
    ∃ key item tail, pairs = (key, item) :: tail ∧ i + 1 < rows.size ∧
      (recordAt rows i).kind = .bytes ∧ wireRowBytes wire (recordAt rows i) = key ∧
      itemAt rows wire (i + 1) = item ∧
      (childIndices rows (i + 1 + (recordAt rows (i + 1)).items) rows.size).map (itemAt rows wire) =
        flatten tail := by
  rw [childIndices, if_pos active, List.map_cons] at view
  cases pairs with
  | nil => contradiction
  | cons pair tail =>
    obtain ⟨key, item⟩ := pair
    change itemAt rows wire i ::
      (childIndices rows (i + max 1 (recordAt rows i).items) rows.size).map (itemAt rows wire) =
      .bytes key :: item :: flatten tail at view
    obtain ⟨head, rest⟩ := List.cons.inj view
    rw [itemAt.eq_def, dif_pos active] at head
    dsimp only at head
    have kind : (recordAt rows i).kind = .bytes := by
      cases k : (recordAt rows i).kind
      · rfl
      · rw [k] at head
        contradiction
    have keyBytes : wireRowBytes wire (recordAt rows i) = key := by
      rw [kind] at head
      exact Item.bytes.inj head
    have items := (wf.record i active).2.2
    rw [kind] at items
    rw [items.1, Nat.max_self] at rest
    have value : i + 1 < rows.size := by
      by_cases existsValue : i + 1 < rows.size
      · exact existsValue
      · rw [childIndices, if_neg existsValue, List.map_nil] at rest
        contradiction
    rw [childIndices, if_pos value, List.map_cons] at rest
    obtain ⟨valueItem, later⟩ := List.cons.inj rest
    rw [Nat.max_eq_right (wf.record (i + 1) value).1] at later
    exact ⟨key, item, tail, rfl, value, kind, keyBytes, valueItem, later⟩

private theorem canonicalCheckedPairScan {base target encoded table out stack off wire rows s t n}
    {record : Enr} {key : ByteArray}
    (loan : PairLoan base target encoded table out stack)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (bounded : rows.size ≤ 237)
    (sorted : record.pairs.Pairwise (fun a b => keyLt a.1 b.1))
    (identity : record.get KEY_ID = some (.bytes schemeV4))
    (publicKey : record.get keySecp256k1 = some (.bytes key)) (keySize : key.size = 33)
    (run : PairScanResult base (PairInvariant base target encoded table out stack off wire rows) s n t)
    (progress : 3 + 2 * (s.readReg64 .x27).toNat ≤ (s.readReg64 .x25).toNat)
    (cursor : (s.readReg64 .x25).toNat ≤ rows.size)
    (previous : Option Record) (previousKey : exactPreviousKey s previous)
    (previousFit : ∀ prev, previous = some prev → prev.offset + prev.length ≤ wire.size)
    (pairs : List (ByteArray × Item))
    (view : (childIndices rows (s.readReg64 .x25).toNat rows.size).map (itemAt rows wire) = flatten pairs)
    (sortedTail : pairs.Pairwise (fun a b => keyLt a.1 b.1))
    (membership : ∀ p ∈ pairs, p ∈ record.pairs)
    (afterPrevious : ∀ prev, previous = some prev → ∀ p ∈ pairs, keyLt (wireRowBytes wire prev) p.1) :
    t.pc = base + 0x3c8 := by
  obtain ⟨wf, _⟩ := Discv5.RLPDecode.canonical_table parsed
  have within := decode_rowsWithin parsed
  induction run generalizing previous pairs with
  | @stop start finish inv iteration branch =>
    have rowCount : rows.size < 2 ^ 64 := by omega
    have room := (CanonicalPairCapacity inv bounded progress cursor).2
    have atPair (active : (start.readReg64 .x25).toNat < (start.readReg64 .x24).toNat) :
        let i := (start.readReg64 .x25).toNat
        i < rows.size ∧ pairKeyAccepted start ∧ pairValuePresent start ∧
        (wireRowBytes wire (recordAt rows i) = KEY_ID → itemAt rows wire (i + 1) = .bytes schemeV4) ∧
        (wireRowBytes wire (recordAt rows i) = keySecp256k1 →
          ∃ data : ByteArray, itemAt rows wire (i + 1) = .bytes data ∧ data.size = 33) := by
      rw [inv.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt rowCount] at active
      obtain ⟨k, v, later, pair, val, kind, keyAt, valAt, _⟩ := wirePairAt wf active view
      have first : (k, v) ∈ pairs := by rw [pair]; simp
      have member := membership (k, v) first
      refine ⟨active, (pairKeyAccepted_canonical inv within active previousKey previousFit).mpr
        ⟨kind, fun prev eq => by rw [keyAt]; exact afterPrevious prev eq (k, v) first⟩,
        room.mpr val, ?_, ?_⟩
      · intro id
        have kId := keyAt.symm.trans id
        have lookup := (pairLookup sorted).mpr member
        rw [kId] at lookup
        exact valAt.trans (Option.some.inj (lookup.symm.trans identity))
      · intro isKey
        have kKey := keyAt.symm.trans isKey
        have lookup := (pairLookup sorted).mpr member
        rw [kKey] at lookup
        exact ⟨key, valAt.trans (Option.some.inj (lookup.symm.trans publicKey)), keySize⟩
    cases iteration with
    | exhausted _ done gate => simp [gate, pairBoundary, done]
    | keyRejected _ active invalid _ =>
      exact (invalid (atPair active).2.1).elim
    | valueMissing _ active _ absent _ =>
      exact (absent (atPair active).2.2.1).elim
    | valueProcessed prepared _ active _ present setup effects =>
      obtain ⟨inside, _, _, id, secp⟩ := atPair active
      have safe := validPairNeverRejected loan within inv inside present setup id secp
      have again : finish.pc = base + 0x12c := by simpa only [if_neg safe] using effects.pc
      rcases branch with ok | bad
      · exact ok
      · have different : (0x12c#64) ≠ 0x494#64 := by decide
        exact (different ((BitVec.add_right_inj base).mp (again.symm.trans bad))).elim
  | @next start prepared middle finish k inv advanced _ ih =>
    let i := (start.readReg64 .x25).toNat
    have rowCount : rows.size < 2 ^ 64 := by omega
    have active := advanced.1
    rw [inv.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt rowCount] at active
    obtain ⟨keyName, value, later, pair, index, _, keyAt, valueAt, remainder⟩ := wirePairAt wf active view
    rw [pair] at sortedTail membership
    obtain ⟨above, laterSorted⟩ := List.pairwise_cons.mp sortedTail
    obtain ⟨next, lower, upper, count⟩ := canonicalPairCursor loan wf inv advanced
    apply ih (by rw [count]; omega) upper (some (recordAt rows i))
      (exactPreviousKey_afterAdvance loan parsed inv advanced)
      (fun prev eq => (Option.some.inj eq) ▸ within i active) later
    · rw [next]
      exact remainder
    · exact laterSorted
    · exact fun p inside => membership p (.tail _ inside)
    · intro prev eq p inside
      cases eq
      rw [keyAt]
      exact above p inside

theorem ParserContinuation.rejectReference {base target encoded table out stack off wire returned s}
    (loan : PairLoan base target encoded table out stack)
    (cont : ParserContinuation base target encoded table out stack off wire returned s)
    (admitted : Discv5.RLPDecode.Site.enr.admits wire)
    (pc : s.pc = base + 0x494) {capacity : Nat} (enough : 10240 ≤ capacity) :
    reference capacity wire = .invalidRecord := by
  cases cont with
  | malformed failure bad => exact malformedRecordReference enough admitted bad
  | «prefix» rows parsed rejected => exact badRecordPrefixReference enough parsed rejected
  | pairs rows start n parsed shape _ cursor sentinel count _ _ _ _ scan =>
    unfold reference referenceUsing
    rw [if_neg (Nat.not_lt.mpr enough)]
    cases decoded : EthLib.Networking.Enr.decode wire with
    | error _ => rfl
    | ok record =>
      change (match checkV4 record with | none => Outcome.invalidRecord | some r => Outcome.checked r) =
        Outcome.invalidRecord
      cases checked : checkV4 record with
      | none => rfl
      | some checkedRecord =>
        obtain ⟨_, _, _, id, key, keySize⟩ := checkV4Using_checked checked
        obtain ⟨_, mapped⟩ := checkedRecordNativeView parsed decoded checked
        have sorted := checkKeys_pairwise (decodedRecordShapeAndSequence decoded).2.2.2
        have bound := decodedRowsBound parsed shape.1 shape.2.1.1 shape.2.1.2.1 shape.2.1.2.2
        have wireBound : wire.size ≤ 300 := admitted.2
        have bounded : rows.size ≤ 237 := by omega
        have startIndex : (start.readReg64 .x25).toNat = 3 := by rw [cursor]; rfl
        have room : 3 ≤ rows.size := by have := shape.2.2.1.1; omega
        have success := canonicalCheckedPairScan loan parsed bounded sorted id key keySize scan
          (by rw [count, startIndex]; decide) (startIndex.symm ▸ room)
          none sentinel (by simp) record.pairs (by rwa [startIndex]) sorted (fun _ h => h) (by simp)
        exact ((by decide : (0x3c8#64) ≠ 0x494#64) ((BitVec.add_right_inj base).mp (success.symm.trans pc))).elim

end Discv5.ENRDecode.ARM64
