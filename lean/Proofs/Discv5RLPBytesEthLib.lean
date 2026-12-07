import Proofs.Discv5RLPHeaderEthLib
import Reference.Discv5RLPBytes

namespace Discv5.RLPBytes

open EthLib.Serialization

private def asBytes (data : List (BitVec 8)) : ByteArray := ⟨(data.map UInt8.ofBitVec).toArray⟩

private theorem bytes_size (data : List (BitVec 8)) : (asBytes data).size = data.length := by
  simp [asBytes, ByteArray.size]

private theorem bytes_read (data : List (BitVec 8)) :
    (asBytes data).data.toList.map UInt8.toBitVec = data := by
  simp [asBytes, List.map_map, Function.comp_def]

private theorem prefix_append (encodedPrefix : Except Rlp.RlpError ByteArray) (data : List (BitVec 8)) :
    (encodedPrefix.map (fun pre => pre ++ asBytes data)).map (fun out => out.data.toList.map UInt8.toBitVec) =
      (Discv5.RLPHeader.readEthLib encodedPrefix).map (· ++ data) := by
  cases encodedPrefix with
  | error => rfl
  | ok pre =>
    simp only [Except.map, Discv5.RLPHeader.readEthLib]
    congr 1
    rw [ByteArray.toList_data_append, List.map_append, bytes_read]

theorem ethlib_equivalent (data : List (BitVec 8)) (fits : data.length < 2^64) :
    ethlibEncode data = .ok (reference data) := by
  have encodedPrefix : Discv5.RLPHeader.readEthLib (Rlp.lengthPrefix .bytes (asBytes data).size) =
      .ok (header (BitVec.ofNat 64 data.length)) := by
    have norm : (BitVec.ofNat 64 data.length).toNat = data.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    rw [bytes_size]
    simpa only [norm] using Discv5.RLPHeader.lengthPrefix_ethlib .bytes (BitVec.ofNat 64 data.length)
  have prefixed (large : Rlp.isSingleLowByte (asBytes data) = false) :
      ethlibEncode data = .ok (header (BitVec.ofNat 64 data.length) ++ data) := by
    unfold ethlibEncode
    change (Rlp.encodeBytes (asBytes data)).map _ = _
    rw [Rlp.encodeBytes, large]
    change ((do return (← Rlp.lengthPrefix .bytes (asBytes data).size) ++ asBytes data) :
      Except Rlp.RlpError ByteArray).map _ = _
    have bind : (do return (← Rlp.lengthPrefix .bytes (asBytes data).size) ++ asBytes data) =
        (Rlp.lengthPrefix .bytes (asBytes data).size).map (· ++ asBytes data) := by
      cases Rlp.lengthPrefix .bytes (asBytes data).size <;> rfl
    rw [bind, prefix_append, encodedPrefix]
    rfl
  cases data with
  | nil => exact prefixed rfl
  | cons b tail =>
    cases tail with
    | nil =>
      have test : Rlp.isSingleLowByte (asBytes [b]) = decide (b.toNat < 128) := rfl
      by_cases low : b.toNat < 128
      · unfold ethlibEncode
        change (Rlp.encodeBytes (asBytes [b])).map _ = _
        rw [Rlp.encodeBytes, test, decide_eq_true low]
        simp only [reference, if_pos low, if_true, Except.map]
        exact congrArg Except.ok (bytes_read [b])
      · simpa only [reference, if_neg low] using prefixed (test.trans (decide_eq_false low))
    | cons c rest => exact prefixed rfl

end Discv5.RLPBytes
