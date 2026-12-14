import ImportedProofs.Discv5ENRDecode.CanonicalRecord
import ImportedProofs.Discv5ENRDecode.RowGeometry

namespace Discv5.ENRDecode

open EthLib.Serialization.Rlp
open Rlp.Reference (Head Record Kind recordAt readHeader_sound readHeader_root_end prefix_exact prefixSize itemAt childrenOf childIndices)
open EthLib.Networking.Enr (Enr)

private theorem prefixSize_monotone {a b : Nat} (bound : a ≤ b) : prefixSize a ≤ prefixSize b := by
  unfold prefixSize
  split <;> split
  · omega
  · omega
  · omega
  · have power := (Nat.le_log2 (by omega : a ≠ 0)).1 (Nat.le_refl a.log2)
    have log := (Nat.le_log2 (by omega : b ≠ 0)).2 (Nat.le_trans power bound)
    omega

private theorem prefixSize_of_encoding {kind : PayloadKind} {n : Nat} {prefixBytes : ByteArray}
    (small : n < 2^64) (encoded : lengthPrefix kind n = .ok prefixBytes) :
    prefixBytes.size = prefixSize n := by
  obtain ⟨other, spec, size⟩ := prefix_exact kind n small
  exact congrArg ByteArray.size (Except.ok.inj (encoded.symm.trans spec)) |>.trans size

private theorem encodeSignatureSize {value signed : ByteArray}
    (width : value.size = 64) (encoded : encode (.bytes value) = .ok signed) :
    signed.size = 66 := by
  obtain ⟨header, h, size⟩ := prefix_exact .bytes 64 (by decide)
  change encodeBytes value = .ok signed at encoded
  have ordinary : isSingleLowByte value = false := by
    simp [isSingleLowByte, width]
  simp only [encodeBytes, ordinary, Bool.false_eq_true, if_false, width, h, bind, Except.bind, pure,
    Except.pure] at encoded
  rw [← Except.ok.inj encoded, ByteArray.size_append, width, size]
  decide +kernel

theorem decodedSignatureEnd {wire : ByteArray} {rows : Array Record}
    {signature payload header value : ByteArray}
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (rootList : (recordAt rows 0).kind = .list) (present : 1 < rows.size)
    (sigBytes : (recordAt rows 1).kind = .bytes) (sigWidth : (recordAt rows 1).length = 64)
    (wireBound : wire.size ≤ 300)
    (encodeSig : encode (.bytes value) = .ok signature) (valueWidth : value.size = 64)
    (encodedHeader : lengthPrefix .list (signature ++ payload).size = .ok header)
    (encodedWire : wire = header ++ (signature ++ payload)) :
    (recordAt rows 1).offset + 64 = header.size + signature.size := by
  obtain ⟨_, root, _, child, rootRead, childRead, rootFields, childFields, _⟩ :=
    decodedFirstChildHeads parsed rootList present
  have rootKind : root.kind = .list :=
    (congrArg (fun f : Kind × Nat × Nat => f.1) rootFields).symm.trans rootList
  have childKind : child.kind = .bytes :=
    (congrArg (fun f : Kind × Nat × Nat => f.1) childFields).symm.trans sigBytes
  have childStart : child.start = (recordAt rows 1).offset :=
    (congrArg (fun f : Kind × Nat × Nat => f.2.1) childFields).symm
  have childLength : child.length = 64 :=
    (congrArg (fun f : Kind × Nat × Nat => f.2.2) childFields).symm.trans sigWidth
  have ends := readHeader_root_end rootRead
  have rootShape : root.upstream wire = .list root.start (root.start + root.length)
      (root.listProgress rootKind) (by omega) root.inside := by
    rcases root with ⟨kind, start, length, progress, within, listProgress⟩
    cases rootKind
    rfl
  have headerUpstream := readHeader_sound rootRead
  rw [rootShape] at headerUpstream
  have headerRead := canonicalHeadsOfEnr wireBound headerUpstream
  change lengthPrefix .list (root.start + root.length - root.start) = .ok (wire.extract 0 root.start) at headerRead
  rw [Nat.add_sub_cancel_left] at headerRead
  have headSize := prefixSize_of_encoding (by omega) headerRead
  rw [ByteArray.size_extract, Nat.min_eq_left (by omega), Nat.sub_zero] at headSize
  have wireLen : wire.size = header.size + (signature ++ payload).size := by
    rw [encodedWire, ByteArray.size_append]
  have hSize := prefixSize_of_encoding (by omega) encodedHeader
  have same : root.start = header.size := by
    by_cases lt : root.start < header.size
    · have ge : (signature ++ payload).size ≤ root.length := by omega
      have := prefixSize_monotone ge
      omega
    · by_cases gt : header.size < root.start
      · have le : root.length ≤ (signature ++ payload).size := by omega
        have := prefixSize_monotone le
        omega
      · omega
  have childShape : child.upstream wire =
      .bytes (wire.extract child.start (child.start + child.length)) (child.start + child.length)
        child.progress child.inside := by
    rcases child with ⟨kind, start, length, progress, within, listProgress⟩
    cases childKind
    rfl
  have childUpstream := readHeader_sound childRead
  rw [childShape] at childUpstream
  have signatureRead := canonicalHeadsOfEnr wireBound childUpstream
  have sigValueSize : (wire.extract child.start (child.start + child.length)).size = 64 := by
    rw [ByteArray.size_extract, Nat.min_eq_left (by have := child.inside; omega),
      Nat.add_sub_cancel_left, childLength]
  have sigWireSize := encodeSignatureSize sigValueSize signatureRead
  rw [ByteArray.size_extract, Nat.min_eq_left (by have := child.inside; omega)] at sigWireSize
  have sourceSize := encodeSignatureSize valueWidth encodeSig
  omega

theorem decodedSignatureValue {wire : ByteArray} {rows : Array Record} {record : Enr}
    (decoded : EthLib.Networking.Enr.decode wire = .ok record)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (rootList : (recordAt rows 0).kind = .list) (present : 1 < rows.size)
    (sigBytes : (recordAt rows 1).kind = .bytes) :
    record.signature = wire.extract (recordAt rows 1).offset
      ((recordAt rows 1).offset + (recordAt rows 1).length) := by
  obtain ⟨wf, tree⟩ := Discv5.RLPDecode.canonical_table parsed
  have shape := Except.ok.inj (tree.symm.trans (decodedRecordShape decoded).2)
  rw [itemAt.eq_def, dif_pos wf.nonempty] at shape
  simp only [rootList, List.map_subtype, List.unattach_attach] at shape
  unfold childrenOf at shape
  rw [wf.root, childIndices] at shape
  simp only [Nat.zero_add, if_pos present, List.map_cons] at shape
  have first : itemAt rows wire 1 = .bytes record.signature :=
    (List.cons.inj (Item.list.inj shape)).1
  rw [itemAt.eq_def, dif_pos present] at first
  simp only [sigBytes, Item.bytes.injEq] at first
  exact first.symm

end Discv5.ENRDecode
