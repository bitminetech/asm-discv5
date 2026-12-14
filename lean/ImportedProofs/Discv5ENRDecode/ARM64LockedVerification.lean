import ImportedProofs.Discv5ENRDecode.ARM64LockedPoint

namespace Discv5.ENRDecode.ARM64

open Arm64 Image
open Discv5.Copy.ARM64 (readBytes readBytes_length readBytes_append)
open Discv5.Imported.Secp256k1Verify (inputOfBytes)
open Discv5.Imported.Secp256k1Verify.ARM64 (entryInput inputTag inputX inputHash inputR inputS)
open Crypto.ARM64.Imported (memoryBytes32)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLib.Networking.Enr (Enr)
open EthLib.Serialization.Rlp (encode)
open Rlp.Reference (recordAt Record)
open Discv5.RLPHeader.ARM64 (length tag)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem nativeDigestBytes {m : Memory} {p : BitVec 64} {digest : Vector UInt8 32}
    (value : memoryBytes32 m p = digest.map UInt8.toBitVec) :
    (readBytes m p 32).map UInt8.ofBitVec = digest.toArray.toList := by
  apply List.ext_getElem
  · simp only [List.length_map, readBytes_length, Array.length_toList, Vector.size_toArray]
  · intro i left right
    have index : i < 32 := by simpa only [List.length_map, readBytes_length] using left
    have b := congrArg (fun v : Vector (BitVec 8) 32 => v[i]) value
    simp only [memoryBytes32, Vector.getElem_ofFn, Vector.getElem_map] at b
    simp only [List.getElem_map, copyByte _ _ _ _ index, b,
      UInt8.ofBitVec_toBitVec, Array.getElem_toList, Vector.getElem_toArray]

theorem verifyEntryReadsInputs {base target ready}
    {key : ByteArray} {digest signature : List UInt8}
    (compressed : publishedKeyBytes ready.mem (ready.readReg64 .x21) = key.data.toList)
    (signedContent : (readBytes ready.mem (ready.readReg64 .x20 + 440#64) 32).map UInt8.ofBitVec = digest)
    (signatureBytes : (readBytes ready.mem (ready.readReg64 .x20 + 8#64) 64).map UInt8.ofBitVec = signature) :
    entryInput (verifyEntry base target ready) = inputOfBytes key.data.toList digest signature := by
  let call := verifyEntry base target ready
  have addr0 : call.readReg64 .x0 = ready.readReg64 .x21 + 32#64 := rfl
  have addr1 : call.readReg64 .x1 = ready.readReg64 .x20 + 440#64 := rfl
  have addr2 : call.readReg64 .x2 = ready.readReg64 .x20 + 8#64 := rfl
  have mem : call.mem = ready.mem := rfl
  have compressedAt : (readBytes call.mem (call.readReg64 .x0) 33).map UInt8.ofBitVec = key.data.toList := by
    rw [addr0, mem]
    exact compressed
  have tag : inputTag call = (key.data.toList.headD 0).toNat := by
    rw [← compressedAt]
    rfl
  have x : inputX call = Discv5.Imported.Secp256k1Verify.readBigEndian key.data.toList.tail := by
    rw [← compressedAt, inputX, nativeOctets]
    rfl
  have message : inputHash call = Discv5.Imported.Secp256k1Verify.readBigEndian digest := by
    rw [inputHash, nativeOctets, mem, addr1, signedContent]
  let front := (readBytes call.mem (call.readReg64 .x2) 32).map UInt8.ofBitVec
  let back := (readBytes call.mem (call.readReg64 .x2 + 32#64) 32).map UInt8.ofBitVec
  have frontLength : front.length = 32 := by simp only [front, List.length_map, readBytes_length]
  have sig : signature = front ++ back := by
    rw [← signatureBytes, ← addr2, ← mem]
    change (readBytes call.mem (call.readReg64 .x2) (32 + 32)).map UInt8.ofBitVec = _
    rw [readBytes_append, List.map_append]
  have r : inputR call = Discv5.Imported.Secp256k1Verify.readBigEndian (signature.take 32) := by
    rw [inputR, nativeOctets, sig, ← frontLength, List.take_append_length, frontLength]
  have s : inputS call = Discv5.Imported.Secp256k1Verify.readBigEndian (signature.drop 32) := by
    rw [inputS, nativeOctets, sig, ← frontLength, List.drop_append_length, frontLength]
  change entryInput call = inputOfBytes key.data.toList digest signature
  simp only [entryInput, inputOfBytes, tag, x, message, r, s]

theorem verifyEntryChecksSignature {base target ready}
    {key content : ByteArray} {signature : List UInt8}
    (compressed : publishedKeyBytes ready.mem (ready.readReg64 .x21) = key.data.toList)
    (sig : (readBytes ready.mem (ready.readReg64 .x20 + 8#64) 64).map UInt8.ofBitVec = signature)
    (digest : memoryBytes32 ready.mem (ready.readReg64 .x20 + 440#64) =
      (keccak256 content).map UInt8.toBitVec) :
    (Discv5.Imported.Secp256k1Verify.reference (entryInput (verifyEntry base target ready)) = .checked true) ↔
      verifySignature key.data.toList (keccak256 content).toArray.toList signature := by
  unfold verifySignature
  rw [verifyEntryReadsInputs compressed (nativeDigestBytes digest) sig]
  simp only [decide_eq_true_eq]

private theorem savedSigOffset {encoded table off wire rows} {s : State}
    (memory : AuthenticationTable encoded table off wire rows s.mem)
    (shape : acceptedPrefix wire rows)
    (signature : s.mem.read64 (s.sp + 104#64) = table.base + 56#64) :
    s.mem.read64 (s.mem.read64 (s.sp + 104#64) + 8#64) = BitVec.ofNat 64 (recordAt rows 1).offset := by
  have index := shape.2.1.1
  have sig := pairTableRow memory.items memory.tableRead index
  have row : recordAt rows 1 = rows[1] := by
    simp only [recordAt, Array.getElem?_eq_getElem index, Option.getD_some]
  rw [signature, row]
  exact sig.offset

theorem nativeSignatureCopyBytes {encoded table off wire rows} {s after : State}
    {record : Enr}
    (memory : AuthenticationTable encoded table off wire rows s.mem)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (decoded : EthLib.Networking.Enr.decode wire = .ok record)
    (shape : acceptedPrefix wire rows)
    (wireReg : s.readReg64 .x22 = encoded.base + BitVec.ofNat 64 off)
    (signatureReg : s.mem.read64 (s.sp + 104#64) = table.base + 56#64)
    (copied : SignatureCopied s after) :
    (readBytes after.mem (after.readReg64 .x20 + 8#64) 64).map UInt8.ofBitVec = record.signature.data.toList := by
  have scratch : after.readReg64 .x20 = s.readReg64 .x20 := copied.nonvolatile 20#5 (by decide) (by decide)
  have offset := savedSigOffset memory shape signatureReg
  have exactSig := decodedSignatureValue decoded parsed shape.1 shape.2.1.1 shape.2.1.2.1
  have fit := decode_rowsWithin parsed 1 shape.2.1.1
  rw [shape.2.1.2.2] at fit
  have source := copiedWireInterval memory.input fit
  have wrote := Discv5.Copy.ARM64.read_written s.mem (s.readReg64 .x20 + 8#64)
    (readBytes s.mem (s.readReg64 .x22 +
      s.mem.read64 (s.mem.read64 (s.sp + 104#64) + 8#64)) 64)
    (by rw [readBytes_length]; decide)
  rw [readBytes_length] at wrote
  rw [scratch, copied.memory]
  change (readBytes (s.mem.writeBytes (s.readReg64 .x20 + 8#64) _)
    (s.readReg64 .x20 + 8#64) 64).map UInt8.ofBitVec = _
  rw [wrote, wireReg, offset, exactSig, shape.2.1.2.2]
  exact source

theorem rebuiltContent_fits {base target wire rows s}
    (geometry : ContentGeometry base target wire rows s) (wireBound : wire.size ≤ 300) :
    (rebuiltContent (contentHeaderEntry base target s)).length ≤ 309 := by
  let e := contentHeaderEntry base target s
  have valid : Discv5.RLPHeader.ValidBase (tag e) := Or.inr geometry.listTag
  have bounded : Discv5.LogDistance.bitLength (length e) ≤ 64 :=
    Discv5.LogDistance.bitLength_bound _ _
  have prefixSize : (contentHeaderBytes e).length ≤ 9 := by
    unfold contentHeaderBytes
    rw [Discv5.RLPHeader.ethlibReference_eq _ _ valid]
    simp only [Discv5.RLPHeader.reference, Discv5.RLPHeader.payload, List.length_cons]
    split
    · decide
    · simp only [Discv5.StoreBE.encode_length, Discv5.RLPHeader.lengthBytes]
      omega
  change (rebuiltContent e).length ≤ 309
  simp only [rebuiltContent, List.length_append, readBytes_length]
  have content := geometry.width
  change contentCopyLength e = _ at content
  omega

theorem lockedContentDigest {base target encoded table off wire rows} {signed rebuilt ready : State}
    {record : Enr} {calls : Discv5.Hash.ARM64.CallWords}
    (memory : AuthenticationTable encoded table off wire rows signed.mem)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (decoded : EthLib.Networking.Enr.decode wire = .ok record)
    (shape : acceptedPrefix wire rows)
    (atTable : signed.readReg64 .x23 = table.base + 24)
    (wireReg : signed.readReg64 .x22 = encoded.base + BitVec.ofNat 64 off)
    (signature : signed.mem.read64 (signed.sp + 104#64) = table.base + 56#64)
    (copy : ContentRebuilt base target signed rebuilt)
    (hashed : Discv5.Hash.ARM64.SerialResult (target .hash) calls
      (contentHashEntry base target rebuilt) ready) :
    ∃ content, encode record.content = .ok content ∧
      memoryBytes32 ready.mem (signed.readReg64 .x20 + 440#64) =
        (keccak256 content).map UInt8.toBitVec := by
  have wireBound := (decodedRecordShape decoded).1
  have geometry := contentGeometry (base := base) (target := target) memory parsed shape wireBound atTable signature
  have size := rebuiltContent_fits geometry wireBound
  have scratch : rebuilt.readReg64 .x20 = signed.readReg64 .x20 :=
    copy.nonvolatile 20#5 (by decide) (by decide)
  refine ⟨_, geometryRebuildsRecordContent (base := base) (target := target) memory parsed shape decoded atTable wireReg signature, ?_⟩
  exact rebuiltContentDigest copy.memory copy.cursor scratch (by omega) hashed

end Discv5.ENRDecode.ARM64
