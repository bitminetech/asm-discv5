import Reference.Discv5PacketDecode

namespace Discv5.PacketDecode

open EthLibPacket.Networking.Discv5
open EthLibPacket.Cryptography.Aes (Block)

def Header.Bounds (h : Header) : Prop :=
  h.associated.length ≤ 512 ∧
    match h.authdata with
    | .handshake _ sig key record => sig.size = 64 ∧ key.size = 33 ∧ record.size ≤ 300
    | _ => True

theorem decodeClear_bounds {n : Nat} {iv : Block} {plain : List UInt8} {h : Header}
    (decoded : decodeClear n iv plain = some h) : h.Bounds := by
  unfold decodeClear at decoded
  split at decoded
  · contradiction
  split at decoded
  · contradiction
  cases hf : plain[8]? with
  | none => simp [hf] at decoded
  | some flag =>
    simp only [hf, bind, Option.bind] at decoded
    cases hn : Authdata.vectorOf 12 ((plain.drop 9).take 12) with
    | none => simp [hn] at decoded
    | some nonce =>
      simp only [hn] at decoded
      split at decoded
      · contradiction
      rename_i allowed
      have fit : authSize plain ≤ 473 := by
        apply Nat.le_of_not_gt
        intro notFit
        exact allowed (.inr (.inr notFit))
      have aad : (iv.toList ++ plain.take (23 + authSize plain)).length ≤ 512 := by
        simp only [List.length_append, Vector.length_toList, List.length_take]
        omega
      cases ha : (Authdata.decode flag ((plain.drop 23).take (authSize plain))).toOption with
      | none => simp [ha] at decoded
      | some auth =>
        simp only [ha] at decoded
        cases auth with
        | message id => cases decoded; exact ⟨aad, trivial⟩
        | whoareyou nonce seq => cases decoded; exact ⟨aad, trivial⟩
        | handshake id sig key record =>
          change (if sig.size ≠ 64 ∨ key.size ≠ 33 ∨ 300 < record.size then none else _) = some h at decoded
          split at decoded
          · contradiction
          rename_i accepted
          cases decoded
          exact ⟨aad, Classical.byContradiction (fun h => accepted (.inl h)),
            Classical.byContradiction (fun h => accepted (.inr (.inl h))),
            Nat.le_of_not_gt (fun h => accepted (.inr (.inr h)))⟩

theorem reference_bounds {node : NodeId} {packet : ByteArray} {h : Header}
    (decoded : reference node packet = some h) : h.Bounds := by
  unfold reference at decoded
  split at decoded
  · contradiction
  cases hi : Authdata.vectorOf 16 (packet.data.toList.take 16) with
  | none => simp [hi] at decoded
  | some iv =>
    simp only [hi] at decoded
    exact decodeClear_bounds decoded

end Discv5.PacketDecode
