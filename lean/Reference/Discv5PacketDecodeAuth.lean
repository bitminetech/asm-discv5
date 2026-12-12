import Reference.Discv5PacketDecode

namespace Discv5.PacketDecode

open EthLibPacket.Networking.Discv5

/-- Selection of v4 field extents after the pinned authdata codec. -/
def v4Auth (flag : UInt8) (bytes : List UInt8) : Option Authdata :=
  (Authdata.decode flag bytes).toOption.bind fun auth =>
    match auth with
    | .handshake _ signature ephemeralKey record =>
      if signature.size ≠ 64 ∨ ephemeralKey.size ≠ 33 ∨ 300 < record.size then none else some auth
    | _ => some auth

theorem vectorOf_exists {n : Nat} {bytes : List UInt8} (width : bytes.length = n) :
    ∃ v, Authdata.vectorOf n bytes = some v ∧ v.toList = bytes := by
  unfold Authdata.vectorOf EthLibPacket.Base.exactArray?
  rw [dif_pos (show bytes.toArray.size = n by simpa only [List.size_toArray] using width)]
  exact ⟨_, rfl, List.toList_toArray⟩

theorem vectorOf_none {n : Nat} {bytes : List UInt8} (width : bytes.length ≠ n) :
    Authdata.vectorOf n bytes = none := by
  unfold Authdata.vectorOf EthLibPacket.Base.exactArray?
  rw [dif_neg (show bytes.toArray.size ≠ n by simpa only [List.size_toArray] using width)]

theorem v4_message {bytes : List UInt8} :
    v4Auth 0 bytes = (Authdata.vectorOf 32 bytes).map Authdata.message := by
  unfold v4Auth Authdata.decode
  simp only [if_true]
  cases Authdata.vectorOf 32 bytes <;> rfl

theorem v4_challenge {bytes : List UInt8} :
    v4Auth 1 bytes =
      if bytes.length = 24 then
        (Authdata.vectorOf 16 (bytes.take 16)).map fun nonce =>
          .whoareyou nonce (UInt64.ofNat (EthLibPacket.Base.ByteOrder.ofBE (bytes.drop 16)))
      else none := by
  unfold v4Auth Authdata.decode
  simp only [show (1 : UInt8) ≠ 0 by decide, if_false, if_true]
  by_cases width : bytes.length = 24 <;>
    cases Authdata.vectorOf 16 (bytes.take 16) <;>
    simp only [width, if_true, if_false] <;> rfl

theorem v4_unknown (flag : UInt8) (bytes : List UInt8)
    (different : flag ≠ 0 ∧ flag ≠ 1 ∧ flag ≠ 2) : v4Auth flag bytes = none := by
  unfold v4Auth Authdata.decode
  simp only [if_neg different.1, if_neg different.2.1, if_neg different.2.2]
  rfl

theorem handshake_short (bytes : List UInt8) (short : bytes.length < 34) : v4Auth 2 bytes = none := by
  unfold v4Auth Authdata.decode
  simp only [show (2 : UInt8) ≠ 0 by decide, show (2 : UInt8) ≠ 1 by decide, if_false, if_true]
  cases hTail : bytes.drop 32 with
  | nil => cases Authdata.vectorOf 32 (bytes.take 32) <;> rfl
  | cons sig tail =>
    cases tail with
    | nil => cases Authdata.vectorOf 32 (bytes.take 32) <;> rfl
    | cons key rest =>
      have len := congrArg List.length hTail
      simp only [List.length_drop, List.length_cons] at len
      omega

/-- Once both size bytes are present, project the pinned parser's slices into
the v4 widths and record limit used by the ABI. -/
theorem v4_handshake (bytes rest : List UInt8) (sigSize keySize : UInt8)
    (sizes : bytes.drop 32 = sigSize :: keySize :: rest) :
    v4Auth 2 bytes =
      if sigSize = 64 ∧ keySize = 33 ∧ 97 ≤ rest.length ∧ rest.length ≤ 397 then
        (Authdata.vectorOf 32 (bytes.take 32)).map fun id =>
          .handshake id ⟨(rest.take 64).toArray⟩ ⟨((rest.drop 64).take 33).toArray⟩
            ⟨(rest.drop 97).toArray⟩
      else none := by
  unfold v4Auth Authdata.decode
  simp only [show (2 : UInt8) ≠ 0 by decide, show (2 : UInt8) ≠ 1 by decide, if_false, if_true, sizes]
  cases Authdata.vectorOf 32 (bytes.take 32) with
  | none =>
    change none = _
    split <;> rfl
  | some id =>
    change ((if sigSize.toNat + keySize.toNat ≤ rest.length then
        Except.ok (.handshake id ⟨(rest.take sigSize.toNat).toArray⟩
          ⟨((rest.drop sigSize.toNat).take keySize.toNat).toArray⟩
          ⟨(rest.drop (sigSize.toNat + keySize.toNat)).toArray⟩)
      else Except.error (.authdata 2 bytes.length) : Except PacketError Authdata).toOption.bind _) = _
    by_cases fits : sigSize.toNat + keySize.toNat ≤ rest.length
    · rw [if_pos fits]
      simp only [Except.toOption, Option.bind, ByteArray.size, List.size_toArray, List.length_take, List.length_drop]
      let sig := min sigSize.toNat rest.length
      let key := min keySize.toNat (rest.length - sigSize.toNat)
      let enr := rest.length - (sigSize.toNat + keySize.toNat)
      change (if sig ≠ 64 ∨ key ≠ 33 ∨ 300 < enr then none else _) = _
      have fullSig : sig = sigSize.toNat := Nat.min_eq_left (by omega)
      have fullKey : key = keySize.toNat := Nat.min_eq_left (by omega)
      have sigEq : sigSize.toNat = 64 ↔ sigSize = 64 := by
        constructor
        · intro h
          exact UInt8.toNat_inj.mp h
        · rintro rfl
          rfl
      have keyEq : keySize.toNat = 33 ↔ keySize = 33 := by
        constructor
        · intro h
          exact UInt8.toNat_inj.mp h
        · rintro rfl
          rfl
      rw [fullSig, fullKey]
      by_cases widths : sigSize = 64 ∧ keySize = 33
      · obtain ⟨rfl, rfl⟩ := widths
        change 64 + 33 ≤ rest.length at fits
        change (if 64 ≠ 64 ∨ 33 ≠ 33 ∨ 300 < rest.length - 97 then none else _) = _
        by_cases limit : rest.length ≤ 397
        · rw [if_neg (by omega), if_pos ⟨rfl, rfl, fits, limit⟩]
          rfl
        · rw [if_pos (by omega), if_neg (by simp [limit])]
      · have reject : sigSize.toNat ≠ 64 ∨ keySize.toNat ≠ 33 ∨ 300 < enr := by
          by_cases sig : sigSize = 64
          · exact .inr (.inl (fun key => widths ⟨sig, keyEq.mp key⟩))
          · exact .inl (fun size => sig (sigEq.mp size))
        rw [if_pos reject, if_neg fun all => widths ⟨all.1, all.2.1⟩]
    · rw [if_neg fits]
      have different : ¬ (sigSize = 64 ∧ keySize = 33 ∧ 97 ≤ rest.length ∧ rest.length ≤ 397) := by
        rintro ⟨rfl, rfl, enough, _⟩
        exact fits enough
      rw [if_neg different]
      rfl

end Discv5.PacketDecode
