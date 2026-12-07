import Reference.Discv5RequestMessage
import Proofs.Discv5MsgFinishEthLibMessage
import Proofs.Discv5RLPUIntEthLib

namespace Discv5.RequestMessage

open EthLib.Serialization.Rlp EthLib.Networking.Discv5

private abbrev native := MsgFinish.nativeBytes

private theorem native_append (a b : ByteArray) : native (a ++ b) = native a ++ native b := by
  simp only [MsgFinish.nativeBytes, ByteArray.data_append, Array.toList_append, List.map_append]

private theorem byte_count (a : ByteArray) : (native a).length = a.size := by
  simp only [MsgFinish.nativeBytes, List.length_map, Array.length_toList, ByteArray.size]

private theorem scalar_bytes (x : BitVec 64) :
    ∃ out, encode (.scalar x.toNat) = .ok out ∧ native out = RLPUInt.ethlibReference x := by
  have encoded := RLPUInt.encode_scalar_ethlib x
  cases eq : encode (.scalar x.toNat) with
  | error err =>
    rw [eq] at encoded
    contradiction
  | ok bytes =>
    have matchBytes : native bytes = RLPUInt.reference x := by
      rw [eq] at encoded
      exact Except.ok.inj encoded
    exact ⟨bytes, rfl, matchBytes.trans (RLPUInt.ethlibReference_eq x).symm⟩

private theorem scalar_bound (x : BitVec 64) : (RLPUInt.ethlibReference x).length ≤ 9 := by
  rw [RLPUInt.ethlibReference_eq]
  exact RLPUInt.reference_bound x

theorem distance_payload_bound (distances : List (BitVec 16)) :
    (distanceBody distances).length ≤ 9 * distances.length := by
  induction distances with
  | nil => decide
  | cons head tail ih =>
    simp only [distanceBody, List.flatMap_cons, List.length_append, List.length_cons] at *
    have bound := scalar_bound (head.zeroExtend 64)
    omega

private theorem id_bytes (id : BitVec 64) :
    ∃ out, encode (.bytes (requestId id)) = .ok out ∧ native out = 0x88#8 :: (EthLib.Base.ByteOrder.toBE 8 id.toNat).toList.map UInt8.toBitVec := by
  have size : (requestId id).size = 8 := (EthLib.Base.ByteOrder.toBE 8 id.toNat).size_toArray
  have nonSingle : isSingleLowByte (requestId id) = false := by
    unfold isSingleLowByte
    rw [dif_neg (by omega)]
  have coded : encode (.bytes (requestId id)) = .ok (⟨#[136]⟩ ++ requestId id) := by
    rw [encode, encodeBytes, nonSingle]
    simp only [Bool.false_eq_true, if_false, size]
    rfl
  refine ⟨_, coded, ?_⟩
  rw [native_append]
  rfl

private theorem scalar_items (ds : List (BitVec 16)) :
    ∃ out, joinEncodings ((ds.map BitVec.toNat).map Item.scalar) = .ok out ∧
      native out = distanceBody ds := by
  have appended (rest : List (BitVec 16)) (acc : ByteArray) :
      ∃ out, joinEncodingsFrom ((rest.map BitVec.toNat).map Item.scalar) acc = .ok out ∧
        native out = native acc ++ distanceBody rest := by
    induction rest generalizing acc with
    | nil => exact ⟨acc, rfl, by simp [distanceBody]⟩
    | cons n tail ih =>
      obtain ⟨word, success, data⟩ := scalar_bytes (n.zeroExtend 64)
      have exactNat : (n.zeroExtend 64).toNat = n.toNat := by
        rw [BitVec.toNat_setWidth]
        exact Nat.mod_eq_of_lt (by have := n.isLt; omega)
      rw [exactNat] at success
      obtain ⟨out, encoded, assembled⟩ := ih (acc ++ word)
      refine ⟨out, ?_, ?_⟩
      · simp only [List.map_cons, joinEncodingsFrom, success, Except.bind, bind]
        exact encoded
      · rw [assembled, native_append, data]
        simp only [distanceBody, List.flatMap_cons, List.append_assoc]
  cases ds with
  | nil => exact ⟨.empty, rfl, rfl⟩
  | cons n tail =>
    obtain ⟨word, success, data⟩ := scalar_bytes (n.zeroExtend 64)
    have exactNat : (n.zeroExtend 64).toNat = n.toNat := by
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt (by have := n.isLt; omega)
    rw [exactNat] at success
    obtain ⟨out, encoded, assembled⟩ := appended tail word
    refine ⟨out, ?_, ?_⟩
    · simp only [List.map_cons, joinEncodings, success, Except.bind, bind]
      exact encoded
    · rw [assembled, data]
      rfl

private theorem list_bytes (ds : List (BitVec 16)) (fits : ds.length ≤ 3) :
    ∃ out, encode (.list ((ds.map BitVec.toNat).map Item.scalar)) = .ok out ∧
      native out = BitVec.ofNat 8 (192 + (distanceBody ds).length) :: distanceBody ds := by
  obtain ⟨inside, encoded, fields⟩ := scalar_items ds
  have size : inside.size = (distanceBody ds).length := (byte_count inside).symm.trans (congrArg List.length fields)
  have short : inside.size < 56 := by
    have bound := distance_payload_bound ds
    omega
  let pref : ByteArray := ⟨#[UInt8.ofNat (192 + inside.size)]⟩
  have pre : lengthPrefix .list inside.size = .ok pref := by
    unfold lengthPrefix
    rw [if_pos short]
    rfl
  refine ⟨pref ++ inside, ?_, ?_⟩
  · rw [encode, encoded]
    simp only [bind, Except.bind, pre, pure, Except.pure]
  · rw [native_append, fields]
    change BitVec.ofNat 8 (192 + inside.size) :: distanceBody ds = _
    rw [size]

private theorem fields_encode (id : BitVec 64) (kind : BitVec 8) (seq : BitVec 64)
    (ds : List (BitVec 16)) (fits : ds.length ≤ 3) :
    ∃ out, joinEncodings (message id kind seq ds).fields = .ok out ∧ native out = payload id kind seq ds := by
  obtain ⟨identifier, encodeId, idBytes⟩ := id_bytes id
  by_cases ping : kind = 1
  · obtain ⟨sequence, encodeSeq, seqBytes⟩ := scalar_bytes seq
    have nat : (UInt64.ofNat seq.toNat).toNat = seq.toNat := by
      change seq.toNat % 2^64 = seq.toNat
      exact Nat.mod_eq_of_lt seq.isLt
    refine ⟨identifier ++ sequence, ?_, ?_⟩
    · simp only [message, if_pos ping, Message.fields]
      change joinEncodings [.bytes (requestId id), .scalar (UInt64.ofNat seq.toNat).toNat] = _
      simp only [nat, joinEncodings, joinEncodingsFrom, encodeId, encodeSeq, bind, Except.bind]
    · rw [native_append, idBytes, seqBytes]
      simp only [payload, if_pos ping]
  · obtain ⟨list, encodeList, listBytes⟩ := list_bytes ds fits
    refine ⟨identifier ++ list, ?_, ?_⟩
    · simp only [message, if_neg ping, Message.fields]
      change joinEncodings [.bytes (requestId id), .list ((ds.map BitVec.toNat).map Item.scalar)] = _
      simp only [joinEncodings, joinEncodingsFrom, encodeId, encodeList, bind, Except.bind]
    · rw [native_append, idBytes, listBytes]
      simp only [payload, if_neg ping]

theorem typed_reference (id : BitVec 64) (kind : BitVec 8) (sequence : BitVec 64)
    (distances : List (BitVec 16)) (fits : distances.length ≤ 3) :
    reference id kind sequence distances =
      .ok (MsgFinish.reference (messageType kind) (payload id kind sequence distances)) := by
  obtain ⟨out, fields, same⟩ := fields_encode id kind sequence distances fits
  have bound : (payload id kind sequence distances).length ≤ 37 := by
    unfold payload
    split
    · simp only [List.length_append, List.length_cons, Vector.length_toList, List.length_map]
      have := scalar_bound sequence
      omega
    · simp only [List.length_append, List.length_cons, Vector.length_toList, List.length_map]
      have := distance_payload_bound distances
      omega
  have small : out.size < 2^64 := by rw [← byte_count, same]; omega
  have kindEq : (messageType kind).truncate 8 = (message id kind sequence distances).type.toBitVec := by
    unfold messageType message
    by_cases ping : kind = (1 : BitVec 8)
    · simp only [if_pos ping]
      rfl
    · simp only [if_neg ping]
      rfl
  have result := MsgFinish.ethlib_message_descriptor (messageType kind) (message id kind sequence distances)
    out fields small kindEq
  change MsgFinish.nativeBytes out = _ at same
  rw [same] at result
  exact result.symm

end Discv5.RequestMessage
