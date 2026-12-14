import ImportedProofs.Discv5ENRDecode.CanonicalRecord
import ImportedProofs.Discv5ENRDecode.Reference
import ImportedProofs.Discv5RLPDecode.Reference

namespace Discv5.ENRDecode.Portable

open Rlp.Reference
open EthLib.Networking.Enr (Enr)
open EthLib.Serialization.Rlp (Item Codec)

def wireRowBytes (wire : ByteArray) (row : Record) : ByteArray :=
  wire.extract row.offset (row.offset + row.length)

def signatureShape (rows : Array Record) : Prop :=
  1 < rows.size ∧ (recordAt rows 1).kind = .bytes ∧ (recordAt rows 1).length = 64

def sequenceShape (wire : ByteArray) (rows : Array Record) : Prop :=
  let row := recordAt rows 2
  (2 < rows.size ∧ row.kind = .bytes) ∧
    row.length ≤ 8 ∧ (row.length = 0 ∨ wire.data[row.offset]! ≠ 0)

def acceptedPrefix (wire : ByteArray) (rows : Array Record) : Prop :=
  (recordAt rows 0).kind = .list ∧ signatureShape rows ∧ sequenceShape wire rows

private theorem byteRow {wire : ByteArray} {rows : Array Record} {i : Nat} {bytes : ByteArray}
    (wf : WellFormed rows wire) (inside : i < rows.size)
    (value : itemAt rows wire i = .bytes bytes) :
    (recordAt rows i).kind = .bytes ∧ (recordAt rows i).items = 1 ∧
      bytes = wireRowBytes wire (recordAt rows i) ∧ bytes.size = (recordAt rows i).length := by
  rw [itemAt.eq_def, dif_pos inside] at value
  dsimp only at value
  cases kind : (recordAt rows i).kind with
  | list =>
    rw [kind] at value
    contradiction
  | bytes =>
    rw [kind] at value
    have exactBytes : bytes = wireRowBytes wire (recordAt rows i) := (Item.bytes.inj value).symm
    have fields := (wf.record i inside).2.2
    rw [kind] at fields
    refine ⟨rfl, fields.1, exactBytes, ?_⟩
    rw [exactBytes, wireRowBytes, ByteArray.size_extract, Nat.min_eq_left fields.2, Nat.add_sub_cancel_left]

theorem checkedRecordNativeView {wire : ByteArray} {rows : Array Record}
    {record : Enr}
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (decoded : EthLib.Networking.Enr.decode wire = .ok record)
    (size : record.signature.size = 64) :
    acceptedPrefix wire rows ∧
      (childIndices rows 3 rows.size).map (itemAt rows wire) = EthLib.Networking.Enr.flatten record.pairs := by
  obtain ⟨wf, tree⟩ := Discv5.RLPDecode.canonical_table parsed
  obtain ⟨_, shape, seqDecoded, _⟩ := decodedRecordShapeAndSequence decoded
  obtain ⟨seqBytes, seqItem, seqSize, seqLeading⟩ := uint64DecodedBytes seqDecoded
  have same := Except.ok.inj (tree.symm.trans shape)
  rw [itemAt.eq_def, dif_pos wf.nonempty] at same
  dsimp only at same
  have listRoot : (recordAt rows 0).kind = .list := by
    cases kind : (recordAt rows 0).kind with
    | list => rfl
    | bytes => rw [kind] at same; contradiction
  rw [listRoot] at same
  have children := Item.list.inj same
  simp only [List.map_subtype, List.unattach_attach, childrenOf, wf.root, Nat.zero_add] at children
  have first : 1 < rows.size := by
    rw [childIndices] at children
    by_cases first : 1 < rows.size
    · exact first
    · simp only [if_neg first, List.map_nil] at children
      contradiction
  rw [childIndices, if_pos first, List.map_cons] at children
  obtain ⟨kind1, items1, _, size1⟩ := byteRow wf first (List.cons.inj children).1
  have tail := (List.cons.inj children).2
  rw [items1, Nat.max_self] at tail
  have second : 2 < rows.size := by
    change (childIndices rows 2 rows.size).map (itemAt rows wire) = _ at tail
    rw [childIndices] at tail
    by_cases second : 2 < rows.size
    · exact second
    · simp only [if_neg second, List.map_nil] at tail
      contradiction
  change (childIndices rows 2 rows.size).map (itemAt rows wire) = _ at tail
  rw [childIndices, if_pos second, List.map_cons] at tail
  have seqValue := (List.cons.inj tail).1.trans seqItem
  obtain ⟨kind2, items2, data2, size2⟩ := byteRow wf second seqValue
  have remaining := (List.cons.inj tail).2
  rw [items2, Nat.max_self] at remaining
  refine ⟨⟨listRoot, ⟨first, kind1, size1.symm.trans size⟩,
    ⟨second, kind2⟩, size2 ▸ seqSize, ?_⟩, remaining⟩
  by_cases empty : (recordAt rows 2).length = 0
  · exact .inl empty
  · right
    intro zero
    apply seqLeading
    have inside : 0 < seqBytes.size := by omega
    have fields := (wf.record 2 second).2.2
    rw [kind2] at fields
    have offsetFit : (recordAt rows 2).offset < wire.data.size := by
      change (recordAt rows 2).offset < wire.size
      omega
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simpa only [Array.length_toList] using inside),
      Array.getElem_toList]
    congr 1
    rw [getElem!_pos wire.data (recordAt rows 2).offset offsetFit] at zero
    have firstByte := ByteArray.getElem_extract (data2 ▸ inside : 0 < (wireRowBytes wire (recordAt rows 2)).size)
    subst seqBytes
    change (wire.extract (recordAt rows 2).offset ((recordAt rows 2).offset + (recordAt rows 2).length))[0] = 0
    change wire[(recordAt rows 2).offset] = 0 at zero
    exact firstByte.trans zero

theorem malformedRecordReference {wire : ByteArray} {capacity : Nat} {failure : Status}
    (enough : 10240 ≤ capacity) (admitted : Discv5.RLPDecode.Site.enr.admits wire)
    (malformed : Discv5.RLPDecode.reference .enr wire = .error failure) :
    reference capacity wire = .invalidRecord := by
  unfold reference referenceUsing
  rw [if_neg (Nat.not_lt.mpr enough)]
  cases got : EthLib.Networking.Enr.decode wire with
  | error _ => rfl
  | ok record =>
    obtain ⟨rows, parsed⟩ := (Discv5.RLPDecode.accepts_ethlib admitted).mpr
      ⟨_, (decodedRecordShape got).2⟩
    rw [malformed] at parsed
    contradiction

theorem badRecordPrefixReference {wire : ByteArray} {capacity : Nat} {rows : Array Record}
    (enough : 10240 ≤ capacity) (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (badPrefix : ¬ acceptedPrefix wire rows) : reference capacity wire = .invalidRecord := by
  unfold reference referenceUsing
  rw [if_neg (Nat.not_lt.mpr enough)]
  cases decoded : EthLib.Networking.Enr.decode wire with
  | error _ => rfl
  | ok record =>
    change (match checkV4 record with | none => Outcome.invalidRecord | some r => Outcome.checked r) = Outcome.invalidRecord
    cases verified : checkV4 record with
    | none => rfl
    | some checked => exact (badPrefix (checkedRecordNativeView parsed decoded (checkV4Using_checked verified).2.1).1).elim

end Discv5.ENRDecode.Portable
