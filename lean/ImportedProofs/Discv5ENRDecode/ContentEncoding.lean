import Reference.Discv5ENRDecodeEthLib

namespace Discv5.ENRDecode
open EthLib.Serialization.Rlp
open EthLib.Networking.Enr (Enr flatten)

private theorem joinFrom_prefix (items : List Item) (a b : ByteArray) :
    joinEncodingsFrom items (a ++ b) =
      (joinEncodingsFrom items b).map (a ++ ·) := by
  induction items generalizing b with
  | nil => rfl
  | cons item rest ih =>
    cases h : encode item with
    | error err => simp [joinEncodingsFrom, h, bind, Except.bind, Except.map]
    | ok encoded =>
      simp only [joinEncodingsFrom, h, bind, Except.bind]
      rw [ByteArray.append_assoc, ih]

private theorem joinFrom_empty (items : List Item) :
    joinEncodingsFrom items ByteArray.empty = joinEncodings items := by
  cases items with
  | nil => rfl
  | cons item rest =>
    cases h : encode item with
    | error err => simp [joinEncodings, joinEncodingsFrom, h, bind, Except.bind]
    | ok encoded => simp [joinEncodings, joinEncodingsFrom, h, bind, Except.bind, ByteArray.empty_append]

theorem joinFrom_start (items : List Item) (start : ByteArray) :
    joinEncodingsFrom items start = (joinEncodings items).map (start ++ ·) := by
  simpa only [ByteArray.append_empty, joinFrom_empty] using joinFrom_prefix items start ByteArray.empty

theorem joinEncodings_cons_bytes {item : Item} {items : List Item} {head tail : ByteArray}
    (h : encode item = .ok head) (t : joinEncodings items = .ok tail) :
    joinEncodings (item :: items) = .ok (head ++ tail) := by
  simp only [joinEncodings, h, bind, Except.bind]
  have prefixed := joinFrom_prefix items head ByteArray.empty
  simpa [joinFrom_empty, t, Except.map] using prefixed

theorem encodeSignedContent {record : Enr} {tail header : ByteArray}
    (payload : joinEncodings (Codec.toItem record.seq :: flatten record.pairs) = .ok tail)
    (headerOk : lengthPrefix .list tail.size = .ok header) :
    encode record.content = .ok (header ++ tail) := by
  simp [Enr.content, encode, payload, headerOk, pure, Except.pure, bind, Except.bind]

theorem encodeRecordWithSignature {record : Enr} {signature tail header : ByteArray}
    (sig : encode (.bytes record.signature) = .ok signature)
    (payload : joinEncodings (Codec.toItem record.seq :: flatten record.pairs) = .ok tail)
    (headerOk : lengthPrefix .list (signature ++ tail).size = .ok header) :
    record.encode = .ok (header ++ (signature ++ tail)) := by
  have joined := joinEncodings_cons_bytes sig payload
  simp only [Enr.encode, encode, bind, Except.bind, joined, headerOk, pure, Except.pure]

theorem recordSuffix {record : Enr} {signature tail header wire : ByteArray}
    (sig : encode (.bytes record.signature) = .ok signature)
    (payload : joinEncodings (Codec.toItem record.seq :: flatten record.pairs) = .ok tail)
    (headerOk : lengthPrefix .list (signature ++ tail).size = .ok header)
    (encoded : record.encode = .ok wire) :
    wire.extract (header.size + signature.size) wire.size = tail := by
  have exactWire : wire = header ++ (signature ++ tail) :=
    Except.ok.inj (encoded.symm.trans (encodeRecordWithSignature sig payload headerOk))
  rw [exactWire, ← ByteArray.append_assoc]
  exact ByteArray.extract_append_eq_right (by simp) (by simp)

end Discv5.ENRDecode
