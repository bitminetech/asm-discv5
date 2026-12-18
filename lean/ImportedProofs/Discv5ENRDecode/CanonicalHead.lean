import ImportedProofs.Discv5ENRDecode.CanonicalPayload

namespace Discv5.ENRDecode

open EthLib.Serialization.Rlp
open EthLib.Base

private theorem readBigEndian_lower (wire : ByteArray) (pos k acc : Nat) (fit : pos + k ≤ wire.size) :
    256 ^ k * acc ≤ readBigEndian wire pos k acc fit := by
  induction k generalizing pos acc with
  | zero => simp [readBigEndian]
  | succ k ih =>
    rw [readBigEndian, Nat.pow_succ, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (ih _ _ (by omega))

private theorem twoByteWidth {wire : ByteArray} {pos k : Nat} {fit : pos + k ≤ wire.size}
    (positive : 0 < k) (first : ∀ p : pos < wire.size, wire[pos]'p ≠ 0)
    (bound : readBigEndian wire pos k 0 fit ≤ 1279) : k = 1 ∨ k = 2 := by
  rcases k with _ | k
  · omega
  have inside : pos < wire.size := by omega
  have nonzero : 0 < (wire[pos]'inside).toNat := by
    by_cases zero : (wire[pos]'inside).toNat = 0
    · exact (first inside (UInt8.toNat_inj.mp zero)).elim
    · omega
  rw [readBigEndian] at bound
  have lower := readBigEndian_lower wire (pos + 1) k (256 * 0 + (wire[pos]'inside).toNat) (by omega)
  have max : k < 2 := by
    by_cases h : k < 2
    · exact h
    · have wide := Nat.pow_le_pow_right (by decide : 0 < 256) (Nat.le_of_not_gt h)
      have scale := Nat.le_mul_of_pos_right (256 ^ k) (show 0 < 256 * 0 + (wire[pos]'inside).toNat by omega)
      have := Nat.le_trans wide (Nat.le_trans scale lower)
      have : 256 ^ 2 = 65536 := by decide
      omega
  omega

private theorem byteLength_one {n : Nat} (positive : 0 < n) (small : n < 256) :
    ByteOrder.byteLength n = 1 := by
  have high : n.log2 < 8 := (Nat.log2_lt (by omega)).2 small
  simp only [ByteOrder.byteLength, if_neg (Nat.ne_of_gt positive)]
  omega

private theorem byteLength_two {n : Nat} (low : 256 ≤ n) (small : n ≤ 1279) :
    ByteOrder.byteLength n = 2 := by
  have high : n.log2 < 16 := (Nat.log2_lt (by omega)).2 (by omega)
  have highEnough : 8 ≤ n.log2 := (Nat.le_log2 (by omega)).2 low
  simp only [ByteOrder.byteLength, if_neg (by omega : n ≠ 0)]
  omega

private theorem bigEndian_one {n : Nat} (positive : 0 < n) (small : n < 256) :
    bigEndian n = ⟨#[UInt8.ofNat n]⟩ := by
  simp only [bigEndian, ByteOrder.toBE, byteLength_one positive small, ByteOrder.toBE.go]

private theorem bigEndian_two {n : Nat} (low : 256 ≤ n) (small : n ≤ 1279) :
    bigEndian n = ⟨#[UInt8.ofNat (n / 256), UInt8.ofNat n]⟩ := by
  simp only [bigEndian, ByteOrder.toBE, byteLength_two low small, ByteOrder.toBE.go]

private theorem lengthBytesRead {wire : ByteArray} {pos k : Nat} {fit : pos + k ≤ wire.size}
    (positive : 0 < k) (first : ∀ p : pos < wire.size, wire[pos]'p ≠ 0)
    (bound : readBigEndian wire pos k 0 fit ≤ 1279) :
    bigEndian (readBigEndian wire pos k 0 fit) = wire.extract pos (pos + k) := by
  have openByte : pos < wire.size := by omega
  have firstPositive : 0 < (wire[pos]'openByte).toNat := by
    by_cases zero : (wire[pos]'openByte).toNat = 0
    · exact (first openByte (UInt8.toNat_inj.mp zero)).elim
    · omega
  have firstSmall := (wire[pos]'openByte).toNat_lt
  rcases twoByteWidth positive first bound with rfl | rfl
  · simp only [readBigEndian, Nat.mul_zero, Nat.zero_add]
    change bigEndian (wire[pos]'openByte).toNat = _
    rw [bigEndian_one firstPositive firstSmall, ByteArray.extract_add_one openByte, UInt8.ofNat_toNat]
    rfl
  · have two : pos + 1 < wire.size := by omega
    let a := (wire[pos]'openByte).toNat
    let b := (wire[pos + 1]'two).toNat
    have bSmall : b < 256 := (wire[pos + 1]'two).toNat_lt
    have large : 256 ≤ 256 * a + b := by change 0 < a at firstPositive; omega
    simp only [readBigEndian, Nat.mul_zero, Nat.zero_add] at bound ⊢
    change 256 * a + b ≤ 1279 at bound
    change bigEndian (256 * a + b) = _
    rw [bigEndian_two large bound]
    have highByte : UInt8.ofNat ((256 * a + b) / 256) = wire[pos]'openByte := by
      rw [show (256 * a + b) / 256 = a by omega]
      exact UInt8.ofNat_toNat
    have lowByte : UInt8.ofNat (256 * a + b) = wire[pos + 1]'two := by
      apply UInt8.toNat_inj.mp
      change (256 * a + b) % 256 = b
      omega
    rw [highByte, lowByte, ← wireIntervals_append (mid := pos + 1)
      (Nat.le_succ _) (by omega) fit, ByteArray.extract_add_one openByte,
      show pos + 2 = pos + 1 + 1 by omega, ByteArray.extract_add_one two]
    rfl

private theorem shortPrefixBytes {wire : ByteArray} {pos size : Nat} {inside : pos < wire.size}
    {kind : PayloadKind}
    (small : size < 56) (tag : wire[pos]'inside = UInt8.ofNat (kind.offset + size)) :
    lengthPrefix kind size = .ok (wire.extract pos (pos + 1)) := by
  rw [lengthPrefix, if_pos small, ByteArray.extract_add_one inside, tag]
  rfl

private theorem longPrefixBytes {wire : ByteArray} {pos stop k size : Nat} {fit : stop ≤ wire.size}
    {inside : pos < stop} {kind parsed : PayloadKind} {width : Nat}
    (tag : wire[pos]'(Nat.lt_of_lt_of_le inside fit) = UInt8.ofNat (kind.offset + 55 + k))
    (read : readPrefix.readLongLength wire (pos + 1) stop fit kind k = .ok (parsed, width, size))
    (small : size ≤ 1279) :
    lengthPrefix parsed size = .ok (wire.extract pos (pos + 1 + width)) := by
  unfold readPrefix.readLongLength at read
  split at read
  · contradiction
  next room =>
    split at read
    · contradiction
    next nonzero =>
      split at read
      · contradiction
      next first =>
        dsimp only at read
        split at read
        · contradiction
        next big =>
          cases read
          have fits : pos + 1 + k ≤ wire.size := by omega
          have digits := lengthBytesRead (wire := wire) (pos := pos + 1) (k := k) (fit := fits)
            (by omega) (fun _ => first) small
          have widthEq : (bigEndian (readBigEndian wire (pos + 1) k 0 fits)).size = k := by
            rw [digits, ByteArray.size_extract, Nat.min_eq_left fits, Nat.add_sub_cancel_left]
          rw [lengthPrefix, if_neg big, if_pos (by omega)]
          dsimp only
          rw [widthEq, digits,
            ← wireIntervals_append (mid := pos + 1) (Nat.le_succ _) (by omega) fits,
            ByteArray.extract_add_one (Nat.lt_of_lt_of_le inside fit), tag]
          rfl

private theorem prefixBytes {wire : ByteArray} {pos stop k size : Nat} {fit : stop ≤ wire.size}
    {inside : pos < stop} {kind : PayloadKind}
    (high : ¬wire[pos]'(Nat.lt_of_lt_of_le inside fit) < 0x80)
    (read : readPrefix wire (wire[pos]'(Nat.lt_of_lt_of_le inside fit)) (pos + 1) stop fit =
      .ok (kind, k, size)) (small : size ≤ 1279) :
    lengthPrefix kind size = .ok (wire.extract pos (pos + 1 + k)) := by
  let byte := wire[pos]'(Nat.lt_of_lt_of_le inside fit)
  have byteBound := byte.toNat_lt
  change ¬byte.toNat < 128 at high
  unfold readPrefix at read
  split at read
  next low =>
    change byte.toNat < 184 at low
    cases read
    apply shortPrefixBytes (inside := Nat.lt_of_lt_of_le inside fit) (by change byte.toNat - 128 < 56; omega)
    apply UInt8.toNat_inj.mp
    change byte.toNat = (128 + (byte.toNat - 128)) % 256
    omega
  next noShortBytes =>
    change ¬byte.toNat < 184 at noShortBytes
    split at read
    next long =>
      change byte.toNat < 192 at long
      apply longPrefixBytes (inside := inside) (k := byte.toNat - 183) ?_ read small
      apply UInt8.toNat_inj.mp
      change byte.toNat = (128 + 55 + (byte.toNat - 183)) % 256
      omega
    next notBytes =>
      change ¬byte.toNat < 192 at notBytes
      split at read
      next short =>
        change byte.toNat < 248 at short
        cases read
        apply shortPrefixBytes (inside := Nat.lt_of_lt_of_le inside fit) (by change byte.toNat - 192 < 56; omega)
        apply UInt8.toNat_inj.mp
        change byte.toNat = (192 + (byte.toNat - 192)) % 256
        omega
      next long =>
        change ¬byte.toNat < 248 at long
        apply longPrefixBytes (inside := inside) (k := byte.toNat - 247) ?_ read small
        apply UInt8.toNat_inj.mp
        change byte.toNat = (192 + 55 + (byte.toNat - 247)) % 256
        omega

/-- The length-prefix inversion covers every header that fits after the message type byte,
    including nested lists and both legal long-length widths. -/
theorem canonicalHeadsOfMessage {wire : ByteArray} (wireBound : wire.size ≤ 1279) :
    CanonicalHeads wire := by
  intro pos stop fit head result
  unfold readHead at result
  split at result
  next inside =>
    dsimp only at result
    split at result
    next low =>
      cases result
      change encodeBytes ⟨#[wire[pos]'(Nat.lt_of_lt_of_le inside fit)]⟩ = .ok (wire.extract pos (pos + 1))
      have single : isSingleLowByte ⟨#[wire[pos]'(Nat.lt_of_lt_of_le inside fit)]⟩ = true := by
        change decide (wire[pos]'(Nat.lt_of_lt_of_le inside fit) < 0x80) = true
        exact decide_eq_true low
      rw [encodeBytes, if_pos single, ByteArray.extract_add_one (Nat.lt_of_lt_of_le inside fit)]
      rfl
    next high =>
      cases prefixRead : readPrefix wire (wire[pos]'(Nat.lt_of_lt_of_le inside fit)) (pos + 1) stop fit with
      | error e => simp only [prefixRead, bind, Except.bind] at result; contradiction
      | ok fields =>
        obtain ⟨kind, k, size⟩ := fields
        simp only [prefixRead, bind, Except.bind] at result
        split at result
        next payloadFit =>
          have bound : size ≤ 1279 := by omega
          have original := prefixBytes (inside := inside) high prefixRead bound
          split at result
          next hBytes =>
            split at result
            · contradiction
            next notLow =>
              cases result
              let start := pos + 1 + k
              have extractSize : (wire.extract start (start + size)).size = size := by
                rw [ByteArray.size_extract, Nat.min_eq_left (by omega), Nat.add_sub_cancel_left]
              have mustPrefix : isSingleLowByte (wire.extract start (start + size)) = false := by
                unfold isSingleLowByte
                split
                next one =>
                  apply decide_eq_false
                  intro small
                  have oneSize : size = 1 := extractSize.symm.trans one
                  apply notLow
                  refine ⟨oneSize, ?_⟩
                  have readByte := ByteArray.getElem_extract (b := wire) (i := 0)
                    (show 0 < (wire.extract start (start + size)).size by omega)
                  refine ⟨by omega, ?_⟩
                  simpa only [Nat.add_zero] using (readByte ▸ small : wire[start + 0] < 0x80)
                · rfl
              change encodeBytes (wire.extract start (start + size)) =
                .ok (wire.extract pos (start + size))
              rw [encodeBytes, if_neg (by simp only [mustPrefix, Bool.false_eq_true, not_false_eq_true]), extractSize,
                original]
              exact congrArg Except.ok
                (wireIntervals_append (mid := start) (by omega) (by omega) (Nat.le_trans payloadFit fit))
          next hList =>
            cases result
            change lengthPrefix .list (pos + 1 + k + size - (pos + 1 + k)) = _
            rwa [Nat.add_sub_cancel_left]
        · contradiction
  · contradiction

theorem canonicalHeadsOfEnr {wire : ByteArray} (wireBound : wire.size ≤ 300) :
    CanonicalHeads wire :=
  fun result => canonicalHeadsOfMessage (by omega : wire.size ≤ 1279) result

theorem decodedItemEncoding {wire : ByteArray} {item : Item} (wireBound : wire.size ≤ 300)
    (decoded : decode wire = .ok item) : encode item = .ok wire := by
  let canon : CanonicalHeads wire := fun _proof => canonicalHeadsOfEnr wireBound _proof
  unfold decode decodeItem at decoded
  cases read : readHead wire 0 wire.size (Nat.le_refl _) with
  | error reason => simp [read, bind, Except.bind] at decoded
  | ok head =>
    have header := canon read
    cases head with
    | bytes value next progress fit =>
      simp only [read, bind, Except.bind] at decoded
      split at decoded
      next ends =>
        cases decoded
        simpa only [ends, ByteArray.extract_zero_size] using header
      · contradiction
    | list start next progress ordered fit =>
      simp only [read] at decoded
      cases payloadRead : decodeItems wire start next fit with
      | error reason => simp [payloadRead, bind, Except.bind] at decoded
      | ok items =>
        simp only [payloadRead, bind, Except.bind] at decoded
        split at decoded
        next ends =>
          cases decoded
          have payload := canonicalListPayload canon ordered payloadRead
          have length : (wire.extract start next).size = next - start := by
            rw [ByteArray.size_extract, Nat.min_eq_left fit]
          change lengthPrefix .list (next - start) = .ok (wire.extract 0 start) at header
          simp only [encode, bind, Except.bind, payload]
          rw [length, header]
          have combined := wireIntervals_append (lo := 0) (mid := start) (hi := next)
            (Nat.zero_le _) ordered fit
          change Except.ok (ε := RlpError) (wire.extract 0 start ++ wire.extract start next) = _
          rw [combined, ends, ByteArray.extract_zero_size]
        · contradiction

end Discv5.ENRDecode
