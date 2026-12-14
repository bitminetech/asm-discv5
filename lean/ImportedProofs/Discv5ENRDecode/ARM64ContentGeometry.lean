import ImportedProofs.Discv5ENRDecode.ARM64ContentDigest
import ImportedProofs.Discv5ENRDecode.ARM64ParsedPrefix
import ImportedProofs.Discv5ENRDecode.CanonicalRecordGeometry

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Rlp.Reference
open Rlp.Layout
open Crypto.Baseline (Region)
open Discv5.RLPHeader.ARM64 (length tag output)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

structure AuthenticationTable (encoded table : Region) (off : Nat) (wire : ByteArray)
    (rows : Array Record) (mem : Memory) : Prop where
  input : EncodedAt mem encoded off wire
  items : ItemsAt mem.read8 table 24 rows
  tableRead : PublishedTable mem table rows

theorem PairMemory.authenticationTable {base target encoded table out stack off wire rows mem}
    (has : PairMemory base target encoded table out stack off wire rows mem) :
    AuthenticationTable encoded table off wire rows mem :=
  ⟨has.input, has.items, has.tableRead⟩

theorem AuthenticationTable.transport {encoded table off wire rows m z}
    (has : AuthenticationTable encoded table off wire rows m)
    (kept : ∀ p, encoded.Contains p ∨ table.Contains p → z.cells p = m.cells p) :
    AuthenticationTable encoded table off wire rows z := by
  have readEq (p : BitVec 64) (inside : encoded.Contains p ∨ table.Contains p) :
      z.read8 p = m.read8 p := by
    simp only [Memory.read8, kept p inside]
  refine ⟨has.input.congr (fun p h => readEq p (.inl h)),
    pairTable_congr has.items (fun p h => readEq p (.inr h)), ?_⟩
  intro p h
  rw [Discv5.ENREndpoint.ARM64.canRead_same p 1]
  · exact has.tableRead p h
  · intro n hn
    have zero : n = 0 := by omega
    subst n
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using kept p (.inr (published_table_inside has.items h))

structure ContentGeometry (base : BitVec 64) (target : Callee → BitVec 64)
    (wire : ByteArray) (rows : Array Record) (s : State) : Prop where
  suffixFits : (recordAt rows 1).offset + 64 ≤ wire.size
  source : contentCopySource (contentHeaderEntry base target s) =
    s.readReg64 .x22 + BitVec.ofNat 64 ((recordAt rows 1).offset + 64)
  width : contentCopyLength (contentHeaderEntry base target s) =
    wire.size - ((recordAt rows 1).offset + 64)
  headerWidth : (length (contentHeaderEntry base target s)).toNat =
    wire.size - ((recordAt rows 1).offset + 64)
  listTag : tag (contentHeaderEntry base target s) = 192
  destination : (output (contentHeaderEntry base target s)).base = s.readReg64 .x20 + 72

theorem contentGeometry {base target encoded table off wire rows} {s : State}
    (memory : AuthenticationTable encoded table off wire rows s.mem)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (prefixValid : acceptedPrefix wire rows)
    (range : wire.size ≤ 300)
    (atTable : s.readReg64 .x23 = table.base + 24)
    (signature : s.mem.read64 (s.sp + 104#64) = table.base + 56#64) :
    ContentGeometry base target wire rows s := by
  have sigIndex : 1 < rows.size := prefixValid.2.1.1
  have rootIndex : 0 < rows.size := by omega
  have root := pairTableRow memory.items memory.tableRead rootIndex
  have sig := pairTableRow memory.items memory.tableRead sigIndex
  have sigRow : recordAt rows 1 = rows[1] := by simp [recordAt, Array.getElem?_eq_getElem sigIndex]
  have rootRow : recordAt rows 0 = rows[0] := by simp [recordAt, Array.getElem?_eq_getElem rootIndex]
  have sigOffset : s.mem.read64 (s.mem.read64 (s.sp + 104#64) + 8#64) =
      BitVec.ofNat 64 (recordAt rows 1).offset := by
    rw [signature, sigRow]
    exact sig.offset
  have rootOffset : s.mem.read64 (s.readReg64 .x23 + 8#64) =
      BitVec.ofNat 64 (recordAt rows 0).offset := by
    rw [atTable, rootRow]
    exact root.offset
  have rootLength : s.mem.read64 (s.readReg64 .x23 + 16#64) =
      BitVec.ofNat 64 (recordAt rows 0).length := by
    rw [atTable, rootRow]
    exact root.length
  have rootExtent := decodedRootExtent parsed
  have signatureExtent := decode_rowsWithin parsed 1 sigIndex
  rw [prefixValid.2.1.2.2] at signatureExtent
  let endSignature := (recordAt rows 1).offset + 64
  let entry := contentHeaderEntry base target s
  have suffixOffset : entry.readReg64 .x25 = BitVec.ofNat 64 endSignature := by
    simp (config := {decide := true}) [entry, contentHeaderEntry, Reg.lr, Reg.x12, Reg.x25, Reg.x9,
      Reg.x10, Reg.x26, Reg.x0, Reg.x1, Reg.x2, sigOffset, endSignature, BitVec.ofNat_add]
  have contentLength : entry.readReg64 .x26 = BitVec.ofNat 64 (wire.size - endSignature) := by
    simp (config := {decide := true}) [entry, contentHeaderEntry, Reg.lr, Reg.x12, Reg.x25, Reg.x9,
      Reg.x10, Reg.x26, Reg.x0, Reg.x1, Reg.x2, sigOffset, rootOffset, rootLength]
    rw [← BitVec.ofNat_add, rootExtent, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    have le : (BitVec.ofNat 64 ((recordAt rows 1).offset + 64)).toNat ≤
        (BitVec.ofNat 64 wire.size).toNat := by
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show wire.size < 2^64 by omega),
        Nat.mod_eq_of_lt (show (recordAt rows 1).offset + 64 < 2^64 by omega)]
      exact signatureExtent
    rw [BitVec.toNat_sub_of_le le]
    simp only [BitVec.toNat_ofNat]
    unfold endSignature
    omega
  have source : entry.readReg64 .x22 = s.readReg64 .x22 := by
    simp (config := {decide := true}) [entry, contentHeaderEntry, Reg.lr, Reg.x12, Reg.x25, Reg.x9,
      Reg.x10, Reg.x26, Reg.x0, Reg.x1, Reg.x2, Reg.x22]
  have lenEq : (entry.readReg64 .x26).toNat = wire.size - endSignature := by
    rw [contentLength, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have lenReg : entry.readReg64 .x1 = entry.readReg64 .x26 := by
    simp (config := {decide := true}) [entry, contentHeaderEntry, Reg.lr, Reg.x12, Reg.x25, Reg.x9,
      Reg.x10, Reg.x26, Reg.x0, Reg.x1, Reg.x2]
  refine ⟨signatureExtent, ?_, lenEq, ?_, ?_, ?_⟩
  · change entry.readReg64 .x22 + entry.readReg64 .x25 = _
    rw [source, suffixOffset]
  · change (entry.readReg64 .x1).toNat = _
    rw [lenReg, lenEq]
  · simp (config := {decide := true}) [tag, contentHeaderEntry, Reg.lr, Reg.x2]
  · simp (config := {decide := true}) [output, contentHeaderEntry, Reg.lr, Reg.x0, Reg.x1, Reg.x2, Reg.x20]

theorem copiedWireInterval {encoded : Crypto.Baseline.Region} {m : Memory} {off : Nat}
    {wire : ByteArray} {start count : Nat}
    (input : EncodedAt m encoded off wire) (fit : start + count ≤ wire.size) :
    (Discv5.Copy.ARM64.readBytes m (encoded.base + BitVec.ofNat 64 off + BitVec.ofNat 64 start) count).map
      UInt8.ofBitVec = (wire.extract start (start + count)).data.toList := by
  apply List.ext_getElem
  · simp only [List.length_map, Discv5.Copy.ARM64.readBytes_length, Array.length_toList]
    change count = (wire.extract start (start + count)).size
    rw [ByteArray.size_extract, Nat.min_eq_left fit, Nat.add_sub_cancel_left]
  · intro i hi hj
    have index : i < count := by simpa [Discv5.Copy.ARM64.readBytes_length] using hi
    have wireIndex : start + i < wire.size := by omega
    have exactByte := input.payloadAt ⟨start + i, wireIndex⟩
    simp only [Nat.zero_add, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc] at exactByte
    simp only [List.getElem_map, copyByte _ _ _ _ index, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [exactByte]
    simp only [UInt8.ofBitVec_toBitVec, Array.getElem_toList]
    exact (ByteArray.getElem_extract (show i < (wire.extract start (start + count)).size from by
      simpa only [Array.length_toList] using hj)).symm

theorem ContentGeometry.suffix {base target wire rows s encoded off}
    (geometry : ContentGeometry base target wire rows s)
    (wireReg : s.readReg64 .x22 = encoded.base + BitVec.ofNat 64 off)
    (input : EncodedAt s.mem encoded off wire) :
    (Discv5.Copy.ARM64.readBytes s.mem (contentCopySource (contentHeaderEntry base target s))
      (contentCopyLength (contentHeaderEntry base target s))).map UInt8.ofBitVec =
        (wire.extract ((recordAt rows 1).offset + 64) wire.size).data.toList := by
  let start := (recordAt rows 1).offset + 64
  have total : start + (wire.size - start) = wire.size := Nat.add_sub_of_le geometry.suffixFits
  rw [geometry.source, geometry.width, wireReg]
  simpa only [total] using
    (copiedWireInterval (start := start) (count := wire.size - start) input (Nat.le_of_eq total))

open EthLib.Serialization.Rlp (encode)
open EthLib.Networking.Enr (Enr)

theorem geometryRebuildsRecordContent {base target encoded table off wire rows} {s : State}
    {record : Enr}
    (memory : AuthenticationTable encoded table off wire rows s.mem)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (prefixValid : acceptedPrefix wire rows)
    (decoded : EthLib.Networking.Enr.decode wire = .ok record)
    (atTable : s.readReg64 .x23 = table.base + 24)
    (wireReg : s.readReg64 .x22 = encoded.base + BitVec.ofNat 64 off)
    (signature : s.mem.read64 (s.sp + 104#64) = table.base + 56#64) :
    encode record.content = .ok
      ⟨((rebuiltContent (contentHeaderEntry base target s)).map UInt8.ofBitVec).toArray⟩ := by
  have wireBound := (decodedRecordShape decoded).1
  have geometry := contentGeometry (base := base) (target := target) memory parsed prefixValid wireBound atTable signature
  have valueBytes := decodedSignatureValue decoded parsed prefixValid.1 prefixValid.2.1.1 prefixValid.2.1.2.1
  have signatureWidth : record.signature.size = 64 := by
    have fit := decode_rowsWithin parsed 1 prefixValid.2.1.1
    rw [valueBytes, ByteArray.size_extract, Nat.min_eq_left fit,
      Nat.add_sub_cancel_left, prefixValid.2.1.2.2]
  obtain ⟨encodedSig, payload, header, sig, content, headerOk, wireBytes⟩ := decodedRecordPayload decoded
  have offset := decodedSignatureEnd parsed prefixValid.1 prefixValid.2.1.1
    prefixValid.2.1.2.1 prefixValid.2.1.2.2 wireBound sig signatureWidth headerOk wireBytes
  have suffix := geometry.suffix wireReg memory.input
  rw [offset, recordSuffix sig content headerOk (decodedRecordEncoding decoded)] at suffix
  have payloadBound : payload.size < 2^64 := by
    have h := congrArg ByteArray.size wireBytes
    simp only [ByteArray.size_append] at h
    omega
  obtain ⟨payloadHeader, payloadHeaderOk, _⟩ := Rlp.Reference.prefix_exact .list payload.size payloadBound
  exact rebuiltContentEncoding content payloadHeaderOk suffix

end Discv5.ENRDecode.ARM64
