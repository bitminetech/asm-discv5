import Reference.Discv5ENRTextEthLib

namespace Discv5.ENRTextDecode.EthLibBridge

open EthLib.Base.Base64

/-- Re-encode the sextets after discarding only unused bits of the last sextet. -/
private def canonicalBody : List (BitVec 6) → List Char
  | a :: b :: c :: d :: rest =>
    encodeSextet a.toNat :: encodeSextet b.toNat :: encodeSextet c.toNat ::
      encodeSextet d.toNat :: canonicalBody rest
  | [a, b, c] => [encodeSextet a.toNat, encodeSextet b.toNat, encodeSextet (c.toNat / 4 * 4)]
  | [a, b] => [encodeSextet a.toNat, encodeSextet (b.toNat / 16 * 16)]
  | [a] => [encodeSextet a.toNat]
  | [] => []

private theorem read_encoded {position : Nat} (v : Nat) (bound : v < 64) :
    readSextet position (encodeSextet v) = .ok v := by
  have roundtrip : ∀ x : Fin 64, decodeSextet (encodeSextet x.val) = some x.val := by decide +kernel
  simp only [readSextet, roundtrip ⟨v, bound⟩]

private theorem alphabet_agrees (b : BitVec 8) :
    (decodeSextet (Char.ofNat b.toNat)).map (BitVec.ofNat 6) = alphabet b := by
  revert b
  decide +kernel

private theorem group_four (a b c d : BitVec 6) :
    let n := a.toNat * 2 ^ 18 + b.toNat * 2 ^ 12 + c.toNat * 2 ^ 6 + d.toNat
    [UInt8.ofNat (n / 2 ^ 16), UInt8.ofNat (n / 2 ^ 8 % 256), UInt8.ofNat (n % 256)] =
      [firstByte a b, secondByte b c, thirdByte c d].map UInt8.ofBitVec := by
  dsimp
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  have hfirst : (firstByte a b).toNat =
      (a.toNat * 2 ^ 18 + b.toNat * 2 ^ 12 + c.toNat * 2 ^ 6 + d.toNat) / 2 ^ 16 % 256 := by
    simp only [firstByte, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      BitVec.toNat_append]
    rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega)]
    simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  have hsecond : (secondByte b c).toNat =
      (a.toNat * 2 ^ 18 + b.toNat * 2 ^ 12 + c.toNat * 2 ^ 6 + d.toNat) / 2 ^ 8 % 256 := by
    simp only [secondByte, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      BitVec.toNat_append]
    rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega)]
    simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  have hthird : (thirdByte c d).toNat =
      (a.toNat * 2 ^ 18 + b.toNat * 2 ^ 12 + c.toNat * 2 ^ 6 + d.toNat) % 256 := by
    simp only [thirdByte, BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_append]
    rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega)]
    simp only [Nat.shiftLeft_eq]
    omega
  simp only [List.cons.injEq, and_true]
  apply And.intro
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    simpa using hfirst.symm
  apply And.intro
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    simp only [UInt8.toBitVec_ofNat', BitVec.toNat_ofNat]
    omega
  · apply UInt8.toBitVec_inj.mp
    apply BitVec.eq_of_toNat_eq
    simp only [UInt8.toBitVec_ofNat', BitVec.toNat_ofNat]
    omega

private theorem first_trim (a b : BitVec 6) :
    firstByte a (BitVec.ofNat 6 (b.toNat / 16 * 16)) = firstByte a b := by
  apply BitVec.eq_of_toNat_eq
  unfold firstByte
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega), ← Nat.shiftLeft_add_eq_or_of_lt b.isLt]
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  have := b.isLt
  omega

private theorem second_trim (b c : BitVec 6) :
    secondByte b (BitVec.ofNat 6 (c.toNat / 4 * 4)) = secondByte b c := by
  apply BitVec.eq_of_toNat_eq
  unfold secondByte
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (by omega), ← Nat.shiftLeft_add_eq_or_of_lt c.isLt]
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat]
  have := c.isLt
  omega

private theorem ok_bind {α β ε : Type} (value : α) (next : α → Except ε β) :
    ((Except.ok value) >>= next) = next value := rfl

private theorem canonical_two (start : Nat) (a b : BitVec 6) :
    decodeList start (canonicalBody [a,b]) = .ok ([firstByte a b].map UInt8.ofBitVec) := by
  let t := BitVec.ofNat 6 (b.toNat / 16 * 16)
  have ht : t.toNat = b.toNat / 16 * 16 := by
    have := b.isLt
    simp only [t, BitVec.toNat_ofNat]
    omega
  have pad : (a.toNat * 2 ^ 18 + t.toNat * 2 ^ 12) % 2 ^ 16 = 0 := by rw [ht]; omega
  have pair := congrArg List.head? (group_four a t (0#6) (0#6))
  simp only [List.head?_cons, Option.some.injEq, BitVec.toNat_ofNat, Nat.zero_mod,
    Nat.zero_mul, Nat.add_zero, List.map_cons] at pair
  have chars : canonicalBody [a,b] = [encodeSextet a.toNat, encodeSextet t.toNat] := by
    change [encodeSextet a.toNat, encodeSextet (b.toNat / 16 * 16)] = _
    rw [ht]
  rw [chars, decodeList.eq_3, read_encoded _ a.isLt, ok_bind, read_encoded _ t.isLt, ok_bind,
    if_pos pad, pair, show firstByte a t = firstByte a b from first_trim a b]
  rfl

private theorem canonical_three (start : Nat) (a b c : BitVec 6) :
    decodeList start (canonicalBody [a,b,c]) = .ok ([firstByte a b, secondByte b c].map UInt8.ofBitVec) := by
  let t := BitVec.ofNat 6 (c.toNat / 4 * 4)
  have ht : t.toNat = c.toNat / 4 * 4 := by
    have := c.isLt
    simp only [t, BitVec.toNat_ofNat]
    omega
  have pad : (a.toNat * 2 ^ 18 + b.toNat * 2 ^ 12 + t.toNat * 2 ^ 6) % 2 ^ 8 = 0 := by rw [ht]; omega
  have pair := congrArg (·.take 2) (group_four a b t (0#6))
  simp only [List.take_succ_cons, List.take_zero, BitVec.toNat_ofNat, Nat.zero_mod,
    Nat.add_zero, List.map_cons] at pair
  have chars : canonicalBody [a,b,c] =
      [encodeSextet a.toNat, encodeSextet b.toNat, encodeSextet t.toNat] := by
    change [encodeSextet a.toNat, encodeSextet b.toNat, encodeSextet (c.toNat / 4 * 4)] = _
    rw [ht]
  rw [chars, decodeList.eq_2, read_encoded _ a.isLt, ok_bind, read_encoded _ b.isLt, ok_bind,
    read_encoded _ t.isLt, ok_bind, if_pos pad, pair, second_trim]
  rfl

private theorem canonical_four (start : Nat) (a b c d : BitVec 6) (tail : List Char)
    (bytes : List UInt8) (decoded : decodeList (start + 4) tail = .ok bytes) :
    decodeList start (encodeSextet a.toNat :: encodeSextet b.toNat :: encodeSextet c.toNat ::
      encodeSextet d.toNat :: tail) = .ok ([firstByte a b, secondByte b c, thirdByte c d].map UInt8.ofBitVec ++ bytes) := by
  rw [decodeList.eq_1, read_encoded _ a.isLt, ok_bind, read_encoded _ b.isLt, ok_bind,
    read_encoded _ c.isLt, ok_bind, read_encoded _ d.isLt, ok_bind, decoded, ok_bind]
  exact congrArg (fun head : List UInt8 => (Except.ok (head ++ bytes) : Except Base64Error _))
    (group_four a b c d)

private theorem canonical_decode (start : Nat) (sextets : List (BitVec 6))
    (lengthOK : sextets.length % 4 ≠ 1) :
    decodeList start (canonicalBody sextets) = .ok ((groups sextets).map UInt8.ofBitVec) := by
  induction sextets using canonicalBody.induct generalizing start with
  | case1 a b c d tail ih =>
    have tailOK : tail.length % 4 ≠ 1 := by
      intro bad
      apply lengthOK
      simp only [List.length_cons]
      omega
    exact canonical_four start a b c d _ _ (ih (start + 4) tailOK)
  | case2 a b c => exact canonical_three start a b c
  | case3 a b => exact canonical_two start a b
  | case4 => exact False.elim (lengthOK rfl)
  | case5 => rfl

def readAlphabet (byte : BitVec 8) : Option (BitVec 6) :=
  (decodeSextet (Char.ofNat byte.toNat)).map (BitVec.ofNat 6)

private theorem mapped_length {α β : Type} (f : α → Option β) (xs : List α) (ys : List β)
    (mapped : xs.mapM f = some ys) : ys.length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    have : [] = ys := Option.some.inj mapped
    simp [← this]
  | cons x xs ih =>
    simp only [List.mapM_cons] at mapped
    cases head : f x with
    | none => simp [head] at mapped
    | some y =>
      cases tail : xs.mapM f with
      | none => simp [head, tail] at mapped
      | some rest =>
        have equality : y :: rest = ys := by simpa [head, tail] using mapped
        rw [← equality]
        simp [ih rest tail]

private theorem readAlphabet_roundtrip (byte : BitVec 8) (v : BitVec 6)
    (decoded : readAlphabet byte = some v) :
    encodeSextet v.toNat = Char.ofNat byte.toNat := by
  have checked : ∀ b : BitVec 8,
      ((readAlphabet b).map (fun sextet => encodeSextet sextet.toNat)).getD (Char.ofNat b.toNat) =
        Char.ofNat b.toNat := by decide +kernel
  simpa [decoded] using checked byte

private theorem map_reencode (bytes : List (BitVec 8)) (sextets : List (BitVec 6))
    (parsed : bytes.mapM readAlphabet = some sextets) :
    sextets.map (fun x => encodeSextet x.toNat) = bytes.map (fun b => Char.ofNat b.toNat) := by
  induction bytes generalizing sextets with
  | nil =>
    have : [] = sextets := Option.some.inj parsed
    simp [← this]
  | cons byte rest ih =>
    simp only [List.mapM_cons] at parsed
    cases head : readAlphabet byte with
    | none => simp [head] at parsed
    | some x =>
      cases tail : rest.mapM readAlphabet with
      | none => simp [head, tail] at parsed
      | some xs =>
        have same : x :: xs = sextets := by simpa [head, tail] using parsed
        rw [← same]
        simp [readAlphabet_roundtrip byte x head, ih xs tail]

/-- The existing bits already meet the strict decoder's tail rule. -/
def zeroUnused : List (BitVec 6) → Prop
  | [_a, b] => b.toNat % 16 = 0
  | [_a, _b, c] => c.toNat % 4 = 0
  | _ :: _ :: _ :: _ :: rest => zeroUnused rest
  | _ => True

private theorem canonical_unchanged (sextets : List (BitVec 6)) (clean : zeroUnused sextets) :
    canonicalBody sextets = sextets.map (fun v => encodeSextet v.toNat) := by
  match sextets with
  | [] => rfl
  | [_] => rfl
  | [a, b] =>
    have last : b.toNat / 16 * 16 = b.toNat := by
      have : b.toNat % 16 = 0 := clean
      omega
    simp only [canonicalBody, last, List.map_cons, List.map_nil]
  | [a, b, c] =>
    have last : c.toNat / 4 * 4 = c.toNat := by
      have : c.toNat % 4 = 0 := clean
      omega
    simp only [canonicalBody, last, List.map_cons, List.map_nil]
  | a :: b :: c :: d :: rest =>
    simp only [canonicalBody, List.map_cons, canonical_unchanged rest clean]

theorem strict_decode_of_canonical (start : Nat) (bytes : List (BitVec 8))
    (sextets : List (BitVec 6)) (parsed : bytes.mapM alphabet = some sextets)
    (lengthOK : bytes.length % 4 ≠ 1) (clean : zeroUnused sextets) :
    decodeList start (bytes.map (fun b => Char.ofNat b.toNat)) =
      .ok ((groups sextets).map UInt8.ofBitVec) := by
  have ethParsed : bytes.mapM readAlphabet = some sextets := by
    rw [show readAlphabet = alphabet from funext alphabet_agrees]
    exact parsed
  rw [← map_reencode bytes sextets ethParsed, ← canonical_unchanged sextets clean]
  exact canonical_decode start sextets (mapped_length alphabet bytes sextets parsed ▸ lengthOK)

private theorem err_bind {α β ε : Type} (err : ε) (next : α → Except ε β) :
    ((Except.error err) >>= next) = Except.error err := rfl

private theorem two_pad_nonzero (a b : Nat) (bits : b % 16 ≠ 0) :
    (a * 262144 + b * 4096) % 65536 ≠ 0 := by omega

private theorem three_pad_nonzero (a b c : Nat) (bits : c % 4 ≠ 0) :
    (a * 262144 + b * 4096 + c * 64) % 256 ≠ 0 := by omega

private theorem reject_two_pad (start : Nat) (a b : BitVec 6) (dirty : b.toNat % 16 ≠ 0) :
    decodeList start [encodeSextet a.toNat, encodeSextet b.toNat] =
      .error (.nonZeroPadBits (start + 1) (encodeSextet b.toNat)) := by
  have pad : (a.toNat * 2 ^ 18 + b.toNat * 2 ^ 12) % 2 ^ 16 ≠ 0 :=
    two_pad_nonzero a.toNat b.toNat dirty
  rw [decodeList.eq_3, read_encoded _ a.isLt, ok_bind, read_encoded _ b.isLt, ok_bind]
  exact if_neg pad

private theorem reject_three_pad (start : Nat) (a b c : BitVec 6) (dirty : c.toNat % 4 ≠ 0) :
    decodeList start [encodeSextet a.toNat, encodeSextet b.toNat, encodeSextet c.toNat] =
      .error (.nonZeroPadBits (start + 2) (encodeSextet c.toNat)) := by
  have pad : (a.toNat * 2 ^ 18 + b.toNat * 2 ^ 12 + c.toNat * 2 ^ 6) % 2 ^ 8 ≠ 0 :=
    three_pad_nonzero a.toNat b.toNat c.toNat dirty
  rw [decodeList.eq_2, read_encoded _ a.isLt, ok_bind, read_encoded _ b.isLt, ok_bind,
    read_encoded _ c.isLt, ok_bind]
  exact if_neg pad

private theorem reencoded_prefix_error (start : Nat) (a b c d : BitVec 6) (tail : List Char)
    (err : Base64Error) (rejected : decodeList (start + 4) tail = .error err) :
    decodeList start (encodeSextet a.toNat :: encodeSextet b.toNat :: encodeSextet c.toNat ::
      encodeSextet d.toNat :: tail) = .error err := by
  simp only [decodeList, read_encoded _ a.isLt, read_encoded _ b.isLt, read_encoded _ c.isLt,
    read_encoded _ d.isLt, ok_bind, rejected, err_bind]

private theorem dirty_tail_fails (start : Nat) (sextets : List (BitVec 6))
    (dirty : ¬zeroUnused sextets) :
    ∃ error, decodeList start (sextets.map (fun v => encodeSextet v.toNat)) = .error error := by
  induction sextets using canonicalBody.induct generalizing start with
  | case1 a b c d rest ih =>
    obtain ⟨err, rejected⟩ := ih (start + 4) dirty
    exact ⟨err, reencoded_prefix_error start a b c d _ err rejected⟩
  | case2 a b c =>
    exact ⟨_, reject_three_pad start a b c dirty⟩
  | case3 a b =>
    exact ⟨_, reject_two_pad start a b dirty⟩
  | case4 => exact False.elim (dirty trivial)
  | case5 => exact False.elim (dirty trivial)

theorem strict_decode_rejects_dirty_tail (start : Nat) (bytes : List (BitVec 8))
    (sextets : List (BitVec 6)) (parsed : bytes.mapM alphabet = some sextets)
    (dirty : ¬zeroUnused sextets) :
    ∃ error, decodeList start (bytes.map (fun b => Char.ofNat b.toNat)) = .error error := by
  have ethParsed : bytes.mapM readAlphabet = some sextets := by
    rw [show readAlphabet = alphabet from funext alphabet_agrees]
    exact parsed
  rw [← map_reencode bytes sextets ethParsed]
  exact dirty_tail_fails start sextets dirty

private theorem bad_char_at (pos : Nat) (byte : BitVec 8) (invalid : alphabet byte = none) :
    readSextet pos (Char.ofNat byte.toNat) = .error (.invalidChar pos (Char.ofNat byte.toNat)) := by
  have notSextet := (alphabet_agrees byte).trans invalid
  unfold readSextet
  cases h : decodeSextet (Char.ofNat byte.toNat) <;> simp [h] at notSextet ⊢

private theorem good_char_at (pos : Nat) (byte : BitVec 8) (v : BitVec 6)
    (valid : alphabet byte = some v) :
    readSextet pos (Char.ofNat byte.toNat) = .ok v.toNat := by
  have encoded : encodeSextet v.toNat = Char.ofNat byte.toNat :=
    readAlphabet_roundtrip byte v ((alphabet_agrees byte).trans valid)
  rw [← encoded]
  exact read_encoded _ v.isLt


theorem strict_decode_rejects_invalid_alphabet (start : Nat) (bytes : List (BitVec 8))
    (parsed : bytes.mapM alphabet = none) :
    ∃ error, decodeList start (bytes.map (fun b => Char.ofNat b.toNat)) = .error error := by
  match bytes with
  | [] => contradiction
  | [_] => exact ⟨_, rfl⟩
  | [a, b] =>
    cases ha : alphabet a with
    | none => exact ⟨_, by simp only [List.map_cons, List.map_nil, decodeList, bad_char_at _ _ ha, err_bind] <;> rfl⟩
    | some x =>
      cases hb : alphabet b with
      | none => exact ⟨_, by simp only [List.map_cons, List.map_nil, decodeList,
          good_char_at _ _ _ ha, bad_char_at _ _ hb, ok_bind, err_bind] <;> rfl⟩
      | some y => simp [List.mapM_cons, ha, hb] at parsed
  | [a, b, c] =>
    cases ha : alphabet a with
    | none => exact ⟨_, by simp only [List.map_cons, List.map_nil, decodeList, bad_char_at _ _ ha, err_bind] <;> rfl⟩
    | some x =>
      cases hb : alphabet b with
      | none => exact ⟨_, by simp only [List.map_cons, List.map_nil, decodeList,
          good_char_at _ _ _ ha, bad_char_at _ _ hb, ok_bind, err_bind] <;> rfl⟩
      | some y =>
        cases hc : alphabet c with
        | none => exact ⟨_, by simp only [List.map_cons, List.map_nil, decodeList,
            good_char_at _ _ _ ha, good_char_at _ _ _ hb, bad_char_at _ _ hc, ok_bind, err_bind] <;> rfl⟩
        | some z => simp [List.mapM_cons, ha, hb, hc] at parsed
  | a :: b :: c :: d :: rest =>
    cases ha : alphabet a with
    | none => exact ⟨_, by simp only [List.map_cons, decodeList, bad_char_at _ _ ha, err_bind] <;> rfl⟩
    | some w =>
      cases hb : alphabet b with
      | none => exact ⟨_, by simp only [List.map_cons, decodeList,
          good_char_at _ _ _ ha, bad_char_at _ _ hb, ok_bind, err_bind] <;> rfl⟩
      | some x =>
        cases hc : alphabet c with
        | none => exact ⟨_, by simp only [List.map_cons, decodeList,
            good_char_at _ _ _ ha, good_char_at _ _ _ hb, bad_char_at _ _ hc, ok_bind, err_bind] <;> rfl⟩
        | some y =>
          cases hd : alphabet d with
          | none => exact ⟨_, by simp only [List.map_cons, decodeList,
              good_char_at _ _ _ ha, good_char_at _ _ _ hb, good_char_at _ _ _ hc,
              bad_char_at _ _ hd, ok_bind, err_bind] <;> rfl⟩
          | some z =>
            have tail : rest.mapM alphabet = none := by
              cases ht : rest.mapM alphabet <;> simp [List.mapM_cons, ha, hb, hc, hd, ht] at parsed ⊢
            obtain ⟨err, failed⟩ := strict_decode_rejects_invalid_alphabet (start + 4) rest tail
            exact ⟨err, by simp only [List.map_cons, decodeList, good_char_at _ _ _ ha,
              good_char_at _ _ _ hb, good_char_at _ _ _ hc, good_char_at _ _ _ hd, ok_bind,
              failed, err_bind] <;> rfl⟩

theorem strict_decode_rejects_single_remainder (start : Nat) (bytes : List (BitVec 8))
    (badLength : bytes.length % 4 = 1) :
    ∃ error, decodeList start (bytes.map (fun b => Char.ofNat b.toNat)) = .error error := by
  match parsed : bytes.mapM alphabet with
  | none => exact strict_decode_rejects_invalid_alphabet start bytes parsed
  | some sextets =>
    have ethParsed : bytes.mapM readAlphabet = some sextets := by
      rw [show readAlphabet = alphabet from funext alphabet_agrees]
      exact parsed
    rw [← map_reencode bytes sextets ethParsed]
    have invalid : sextets.length % 4 = 1 := by rw [mapped_length alphabet bytes sextets parsed, badLength]
    clear parsed ethParsed badLength
    induction sextets using canonicalBody.induct generalizing start with
    | case1 a b c d rest ih =>
      have tail : rest.length % 4 = 1 := by simp only [List.length_cons] at invalid; omega
      obtain ⟨err, failed⟩ := ih (start + 4) tail
      exact ⟨err, by simp only [List.map_cons, decodeList, read_encoded _ a.isLt, read_encoded _ b.isLt,
        read_encoded _ c.isLt, read_encoded _ d.isLt, ok_bind, failed, err_bind] <;> rfl⟩
    | case2 => simp at invalid
    | case3 => simp at invalid
    | case4 => exact ⟨_, rfl⟩
    | case5 => contradiction


instance decidableUnused (xs : List (BitVec 6)) : Decidable (zeroUnused xs) :=
  match xs with
  | [_, b] => inferInstanceAs (Decidable (b.toNat % 16 = 0))
  | [_, _, c] => inferInstanceAs (Decidable (c.toNat % 4 = 0))
  | _ :: _ :: _ :: _ :: rest => decidableUnused rest
  | [] => isTrue trivial
  | [_] => isTrue trivial

def replayReference (text : List (BitVec 8)) (recordSize : Nat) : Result :=
  match payload text with
  | none => .invalidText
  | some sextets =>
    if zeroUnused sextets then
      let bytes := groups sextets
      if 24 + bytes.length ≤ recordSize then .decoded bytes else .smallBuffer
    else .invalidText

private theorem repack_bytes (bytes : List (BitVec 8)) :
    List.map (UInt8.toBitVec ∘ UInt8.ofBitVec) bytes = bytes := by
  induction bytes with
  | nil => rfl
  | cons byte rest ih => simpa using congrArg (byte :: ·) ih

theorem strict_reference_agrees (text : List (BitVec 8)) (capacity : Nat) :
    ethLibReference text capacity = replayReference text capacity := by
  match text with
  | [] | [_] | [_, _] | [_, _, _] => rfl
  | e :: n :: r :: colon :: body =>
    by_cases hasPrefix : e = 101#8 ∧ n = 110#8 ∧ r = 114#8 ∧ colon = 58#8
    · simp only [ethLibReference, replayReference, payload, hasPrefix.1, hasPrefix.2.1,
        hasPrefix.2.2.1, hasPrefix.2.2.2, true_and, if_true]
      by_cases lengthOK : body.length % 4 ≠ 1
      · simp only [if_pos lengthOK]
        cases parsed : body.mapM alphabet with
        | none =>
          obtain ⟨_, error⟩ := strict_decode_rejects_invalid_alphabet 4 body parsed
          rw [error]
        | some sextets =>
          by_cases tailOK : zeroUnused sextets
          · rw [strict_decode_of_canonical 4 body sextets parsed lengthOK tailOK]
            simp [tailOK, List.map_map, repack_bytes]
          · obtain ⟨_, error⟩ := strict_decode_rejects_dirty_tail 4 body sextets parsed tailOK
            simp [tailOK, error]
      · have wrong : body.length % 4 = 1 := Classical.not_not.mp lengthOK
        obtain ⟨_, error⟩ := strict_decode_rejects_single_remainder 4 body wrong
        simp [lengthOK, error]
    · have bad : ¬(e = 101#8 ∧ n = 110#8 ∧ r = 114#8 ∧ colon = 58#8 ∧ body.length % 4 ≠ 1) :=
        fun h => hasPrefix ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
      simp only [ethLibReference, if_neg hasPrefix, replayReference, payload, if_neg bad]

end Discv5.ENRTextDecode.EthLibBridge
