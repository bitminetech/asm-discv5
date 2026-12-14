import ImportedProofs.Discv5ENRDecode.CanonicalScalar

namespace Discv5.ENRDecode

open EthLib.Serialization.Rlp
open EthLib.Networking.Enr (Enr flatten readPairs checkKeys KEY_ID MAX_RECORD_SIZE)

theorem readPairs_flatten {items : List Item} {pairs : List (ByteArray × Item)}
    (decoded : readPairs items = .ok pairs) : flatten pairs = items := by
  cases items with
  | nil =>
    change Except.ok (ε := EthLib.Networking.Enr.EnrError) [] = .ok pairs at decoded
    cases decoded
    rfl
  | cons head tail =>
    cases tail with
    | nil => cases head <;> contradiction
    | cons value rest =>
      cases head with
      | list _ => contradiction
      | bytes key =>
        rw [readPairs] at decoded
        cases tailRead : readPairs rest with
        | error error => simp [tailRead, bind, Except.bind] at decoded
        | ok tail =>
          simp only [tailRead, bind, Except.bind, pure, Except.pure] at decoded
          cases decoded
          simp only [flatten, readPairs_flatten tailRead]
termination_by items.length

theorem decodedRecordShapeAndSequence {wire : ByteArray} {record : Enr}
    (decoded : EthLib.Networking.Enr.decode wire = .ok record) :
    wire.size ≤ 300 ∧
    decode wire = .ok (.list (.bytes record.signature :: Codec.toItem record.seq :: flatten record.pairs)) ∧
    (Codec.ofItem (Codec.toItem record.seq) : Except RlpError UInt64) = .ok record.seq ∧
    checkKeys record.pairs = .ok () := by
  unfold EthLib.Networking.Enr.decode at decoded
  by_cases oversize : MAX_RECORD_SIZE < wire.size
  · simp only [if_pos oversize, bind, Except.bind] at decoded
    contradiction
  · have bound : wire.size ≤ 300 := Nat.le_of_not_gt oversize
    refine ⟨bound, ?_⟩
    simp only [if_neg oversize, bind, Except.bind, pure, Except.pure] at decoded
    cases rlp : decode wire with
    | error error => simp [rlp, Except.mapError] at decoded
    | ok item =>
      simp only [rlp, Except.mapError] at decoded
      cases item with
      | bytes _ => contradiction
      | list items =>
        cases items with
        | nil => contradiction
        | cons head tail =>
          cases tail with
          | nil => cases head <;> contradiction
          | cons seq rest =>
            cases head with
            | list _ => contradiction
            | bytes signature =>
              cases seqRead : (Codec.ofItem seq : Except RlpError UInt64) with
              | error error => simp [seqRead] at decoded
              | ok number =>
                cases pairsRead : readPairs rest with
                | error error => simp [seqRead, pairsRead] at decoded
                | ok pairs =>
                  cases ordered : checkKeys pairs with
                  | error error =>
                    simp [seqRead, pairsRead, ordered] at decoded
                  | ok _ =>
                    by_cases id : pairs.any (·.1 = KEY_ID)
                    · simp [seqRead, pairsRead, ordered, id] at decoded
                      cases decoded
                      rw [uint64CodecInverse seqRead, readPairs_flatten pairsRead]
                      exact ⟨rfl, seqRead, ordered⟩
                    · simp [seqRead, pairsRead, ordered, id] at decoded

theorem decodedRecordShape {wire : ByteArray} {record : Enr}
    (decoded : EthLib.Networking.Enr.decode wire = .ok record) :
    wire.size ≤ 300 ∧
    decode wire = .ok (.list (.bytes record.signature :: Codec.toItem record.seq :: flatten record.pairs)) :=
  ⟨(decodedRecordShapeAndSequence decoded).1, (decodedRecordShapeAndSequence decoded).2.1⟩

theorem decodedRecordEncoding {wire : ByteArray} {record : Enr}
    (decoded : EthLib.Networking.Enr.decode wire = .ok record) : record.encode = .ok wire :=
  decodedItemEncoding (decodedRecordShape decoded).1 (decodedRecordShape decoded).2

theorem decodedRecordPayload {wire : ByteArray} {record : Enr}
    (decoded : EthLib.Networking.Enr.decode wire = .ok record) :
    ∃ signature payload header,
      encode (.bytes record.signature) = .ok signature ∧
      joinEncodings (Codec.toItem record.seq :: flatten record.pairs) = .ok payload ∧
      lengthPrefix .list (signature ++ payload).size = .ok header ∧
      wire = header ++ (signature ++ payload) := by
  have encoded := decodedRecordEncoding decoded
  unfold Enr.encode encode at encoded
  cases sig : encode (.bytes record.signature) with
  | error error =>
    rw [show joinEncodings (.bytes record.signature :: Codec.toItem record.seq :: flatten record.pairs) =
      Except.error error from by simp [joinEncodings, sig, bind, Except.bind]] at encoded
    contradiction
  | ok signature =>
    cases content : joinEncodings (Codec.toItem record.seq :: flatten record.pairs) with
    | error error =>
      have joined : joinEncodings (.bytes record.signature :: Codec.toItem record.seq :: flatten record.pairs) =
          .error error := by
        simp only [joinEncodings, sig, bind, Except.bind]
        rw [joinFrom_start, content]
        rfl
      rw [joined] at encoded
      contradiction
    | ok payload =>
      rw [joinEncodings_cons_bytes sig content] at encoded
      cases head : lengthPrefix .list (signature ++ payload).size with
      | error error => simp only [head, bind, Except.bind] at encoded; contradiction
      | ok header =>
        simp only [head, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at encoded
        exact ⟨signature, payload, header, rfl, rfl, head, encoded.symm⟩

end Discv5.ENRDecode
