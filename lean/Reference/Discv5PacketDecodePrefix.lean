import Reference.Discv5PacketDecode

set_option maxHeartbeats 1300000

namespace Discv5.PacketDecode

open EthLibPacket.Cryptography.Aes (Block inc xorKeystream)
open EthLibPacket.Networking.Discv5

private theorem go_append (ciph : Block → Block) (m n : Nat) (iv : Block) (data : List UInt8)
    (out : Array UInt8) :
    xorKeystream.go ciph m n iv data out = out ++ xorKeystream.go ciph m n iv data #[] := by
  induction n generalizing iv data out with
  | zero => simp [xorKeystream.go]
  | succ n ih =>
    simp only [xorKeystream.go]
    rw [ih, ih (inc m iv) (data.drop 16) (#[] ++ _)]
    apply Array.toList_inj.mp
    simp [List.append_assoc]

private theorem go_step (ciph : Block → Block) (m n : Nat) (iv : Block) (data : List UInt8) :
    (xorKeystream.go ciph m (n + 1) iv data #[]).toList =
      List.zipWith (· ^^^ ·) (data.take 16) (ciph iv).toList ++
        (xorKeystream.go ciph m n (inc m iv) (data.drop 16) #[]).toList := by
  rw [xorKeystream.go, go_append]
  simp

private theorem go_aligned_prefix (ciph : Block → Block) (m : Nat) (n blocks : Nat)
    (iv : Block) (data : List UInt8) (fuel : n ≤ blocks) (room : 16 * n ≤ data.length) :
    (xorKeystream.go ciph m n iv (data.take (16 * n)) #[]).toList =
      (xorKeystream.go ciph m blocks iv data #[]).toList.take (16 * n) := by
  induction n generalizing blocks iv data with
  | zero => simp [xorKeystream.go]
  | succ n ih =>
    cases blocks with
    | zero => omega
    | succ blocks =>
      have part : 16 ≤ 16 * (n + 1) := by omega
      have full : 16 ≤ data.length := Nat.le_trans part room
      have tail : 16 * n ≤ (data.drop 16).length := by simp only [List.length_drop]; omega
      have head : (List.zipWith (· ^^^ ·) (data.take 16) (ciph iv).toList).length = 16 := by
        simp [List.length_take, Nat.min_eq_left full]
      rw [go_step, go_step, List.take_take, Nat.min_eq_left part, List.drop_take]
      rw [show 16 * (n + 1) - 16 = 16 * n by omega]
      rw [ih blocks (inc m iv) (data.drop 16) (by omega) tail]
      simp only [List.take_append, head, Nat.mul_succ, Nat.add_sub_cancel]
      have keep := List.take_of_length_le (l := List.zipWith (· ^^^ ·) (data.take 16) (ciph iv).toList)
        (i := 16 * n + 16) (by rw [head]; omega)
      rw [keep]

theorem mask_prefix (localId : NodeId) (iv : Block) (bytes : List UInt8) :
    mask localId iv (bytes.take 496) = (mask localId iv bytes).take 496 := by
  by_cases enough : 496 ≤ bytes.length
  · unfold mask EthLibPacket.Cryptography.Aes.ctr xorKeystream
    simp only [ByteArray.size, List.size_toArray, List.length_take,
      Nat.min_eq_left enough]
    exact go_aligned_prefix _ _ 31 _ _ _ (by omega) enough
  · rw [List.take_of_length_le (by omega : bytes.length ≤ 496)]
    have size : (mask localId iv bytes).length = bytes.length := by
      rw [unmasked_agrees, Array.length_toList]
      change (unmasked localId iv ⟨bytes.toArray⟩).size = bytes.length
      rw [unmasked_length]
      exact List.size_toArray
    rw [List.take_of_length_le (by rw [size]; omega)]

private theorem slice_prefix (bytes : List UInt8) (start count : Nat) (fits : start + count ≤ 496) :
    ((bytes.take 496).drop start).take count = (bytes.drop start).take count := by
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

theorem decodeClear_prefix (size : Nat) (iv : Block) (plain : List UInt8) :
    decodeClear size iv (plain.take 496) = decodeClear size iv plain := by
  unfold decodeClear
  rw [List.take_take, show min 6 496 = 6 by decide, slice_prefix _ 6 2 (by decide)]
  have flag : (plain.take 496)[8]? = plain[8]? := by
    rw [List.getElem?_take]
    rfl
  rw [flag, slice_prefix _ 9 12 (by decide)]
  have auth : authSize (plain.take 496) = authSize plain := by
    unfold authSize
    rw [slice_prefix _ 21 2 (by decide)]
  rw [auth]
  split
  · rfl
  split
  · rfl
  simp only [Bind.bind, Option.bind]
  cases plain[8]? with
  | none => rfl
  | some flag =>
    cases  Authdata.vectorOf 12 ((plain.drop 9).take 12) with
    | none => rfl
    | some nonce =>
      let bad := (flag ≠ 1 ∧ size < 87) ∨ size < 39 + authSize plain ∨ 473 < authSize plain
      change (if bad then none else _) = (if bad then none else _)
      by_cases bounds : bad
      · rw [if_pos bounds, if_pos bounds]
      · have within : 23 + authSize plain ≤ 496 := by dsimp [bad] at bounds; omega
        rw [if_neg bounds, if_neg bounds, slice_prefix _ _ _ within, List.take_take, Nat.min_eq_left within]

theorem reference_full_unmask (localId : NodeId) (packet : ByteArray) :
    reference localId packet = (do
      if packet.size < MIN_PACKET_SIZE ∨ MAX_PACKET_SIZE < packet.size then none else
      let iv ← Authdata.vectorOf 16 (packet.data.toList.take 16)
      decodeClear packet.size iv (mask localId iv (packet.data.toList.drop 16))) := by
  unfold reference masked
  simp only [mask_prefix, decodeClear_prefix]

end Discv5.PacketDecode
