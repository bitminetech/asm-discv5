import ImportedProofs.Discv5ENRDecode.ARM64ContentCopy
import ImportedProofs.Discv5ENRDecode.ARM64DigestCalls
import ImportedProofs.Discv5ENRDecode.ContentEncoding

namespace Discv5.ENRDecode.ARM64
open Arm64 Image
open Discv5.RLPHeader.ARM64 (output)
open Discv5.Hash.ARM64 (rawInput)
open Crypto.ARM64.Imported (memoryBytes32)

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

theorem copyByte (m : Memory) (address : BitVec 64) (n i : Nat) (h : i < n) :
    (Discv5.Copy.ARM64.readBytes m address n)[i]'(by simpa only [Discv5.Copy.ARM64.readBytes_length] using h) =
      m.read8 (address + BitVec.ofNat 64 i) := by
  induction n generalizing address i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [Discv5.Copy.ARM64.readBytes]
    | succ i =>
      simp only [Discv5.Copy.ARM64.readBytes, List.getElem_cons_succ]
      rw [ih _ _ (by omega), BitVec.add_assoc]
      change m.read8 (address + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i)) = _
      rw [← BitVec.ofNat_add, Nat.add_comm]

private theorem rawInput_writeBytes (m : Memory) (address : BitVec 64)
    (bytes : List (BitVec 8)) (fit : bytes.length ≤ 2 ^ 64) :
    rawInput (m.writeBytes address bytes) address bytes.length =
      ⟨(bytes.map UInt8.ofBitVec).toArray⟩ := by
  have mapped : (Discv5.Copy.ARM64.readBytes (m.writeBytes address bytes) address bytes.length).map
      UInt8.ofBitVec = bytes.map UInt8.ofBitVec :=
    congrArg (List.map UInt8.ofBitVec) (Discv5.Copy.ARM64.read_written m address bytes fit)
  unfold rawInput
  congr 1
  rw [← mapped]
  apply Array.ext
  · simp [Discv5.Copy.ARM64.readBytes_length]
  · intro i hi hr
    have index : i < bytes.length := by simpa using hi
    simp only [Vector.getElem_toArray, Vector.getElem_ofFn, List.getElem_toArray, List.getElem_map,
      copyByte _ _ _ _ index]

/-- The digest consumed by signature verification is the EthLib Keccak of
the content bytes reconstructed by the linked header and copy. -/
theorem rebuiltContentDigest {base : BitVec 64} {target : Callee → BitVec 64}
    {calls : Discv5.Hash.ARM64.CallWords} {s rebuilt out : State}
    (memory : rebuilt.mem = s.mem.writeBytes (output (contentHeaderEntry base target s)).base
      (rebuiltContent (contentHeaderEntry base target s)))
    (cursor : rebuilt.readReg64 .x0 = (output (contentHeaderEntry base target s)).base +
      BitVec.ofNat 64 (rebuiltContent (contentHeaderEntry base target s)).length)
    (scratch : rebuilt.readReg64 .x20 = s.readReg64 .x20)
    (fit : (rebuiltContent (contentHeaderEntry base target s)).length < 2 ^ 64)
    (digest : Discv5.Hash.ARM64.SerialResult (target .hash) calls
      (contentHashEntry base target rebuilt) out) :
    memoryBytes32 out.mem (s.readReg64 .x20 + 440) =
      (EthLib.Cryptography.Hash.Keccak.keccak256
        ⟨((rebuiltContent (contentHeaderEntry base target s)).map UInt8.ofBitVec).toArray⟩).map
        UInt8.toBitVec := by
  let e := contentHeaderEntry base target s
  have start : (output e).base = s.readReg64 .x20 + 72 := by
    simp (config := {decide := true}) [e, contentHeaderEntry, output, Reg.x0, Reg.x1, Reg.x2, Reg.lr]
  have size : ((output e).base + BitVec.ofNat 64 (rebuiltContent e).length - (output e).base).toNat =
      (rebuiltContent e).length := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  have value := contentDigest digest
  dsimp only at value
  rw [scratch, cursor, ← start, size, memory, rawInput_writeBytes _ _ _ (Nat.le_of_lt fit)] at value
  exact value

open EthLib.Networking.Enr (Enr flatten)
open EthLib.Serialization.Rlp (Codec encode joinEncodings lengthPrefix)
open Discv5.RLPHeader.ARM64 (length tag)

theorem rebuiltContentEncoding {base : BitVec 64} {target : Callee → BitVec 64}
    {s : State} {record : Enr} {payload header : ByteArray}
    (encoded : joinEncodings (Codec.toItem record.seq :: flatten record.pairs) = .ok payload)
    (headerOk : lengthPrefix .list payload.size = .ok header)
    (suffix : (Discv5.Copy.ARM64.readBytes s.mem
      (contentCopySource (contentHeaderEntry base target s))
      (contentCopyLength (contentHeaderEntry base target s))).map UInt8.ofBitVec = payload.data.toList) :
    encode record.content = .ok
      ⟨((rebuiltContent (contentHeaderEntry base target s)).map UInt8.ofBitVec).toArray⟩ := by
  let e := contentHeaderEntry base target s
  have eMem : e.mem = s.mem := rfl
  have width : length e = e.readReg64 .x26 := by
    simp (config := {decide := true}) [e, contentHeaderEntry, length, Reg.x1, Reg.x2, Reg.x26, Reg.lr]
  have selected : tag e = 0xc0#64 := by
    simp (config := {decide := true}) [e, contentHeaderEntry, tag, Reg.x2, Reg.lr]
  have n : (length e).toNat = payload.size := by
    have projected := congrArg List.length suffix
    simpa only [List.length_map, Discv5.Copy.ARM64.readBytes_length, Array.length_toList,
      contentCopyLength, width, ByteArray.size] using projected
  have h : contentHeaderBytes e = header.data.toList.map UInt8.toBitVec := by
    simp [contentHeaderBytes, Discv5.RLPHeader.ethlibReference, Discv5.RLPHeader.readEthLib,
      selected, n, headerOk, Except.map, Except.toOption]
  have bytes : (rebuiltContent e).map UInt8.ofBitVec = (header ++ payload).data.toList := by
    simpa [rebuiltContent, h, eMem, List.map_map, Function.comp_def] using suffix
  rw [encodeSignedContent encoded headerOk]
  change Except.ok (header ++ payload) = .ok ⟨((rebuiltContent e).map UInt8.ofBitVec).toArray⟩
  rw [bytes]

end Discv5.ENRDecode.ARM64
