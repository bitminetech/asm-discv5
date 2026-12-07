import Models.Discv5BucketX86_64

namespace Discv5.Bucket.X86_64

open X86 Discv5.Baseline

theorem offset_in {r : Region} (valid : r.Valid) {i : Nat} (off : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  change r.base.toNat + r.size ≤ 2 ^ 64 at valid
  change r.base.toNat ≤ (r.base + BitVec.ofNat 64 i).toNat ∧
    (r.base + BitVec.ofNat 64 i).toNat < r.base.toNat + r.size
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show r.base.toNat + i < 2 ^ 64 by omega)]
  omega

theorem writeN_outside (m : Mem) (base addr value : Address) (n : Nat)
    (outside : ∀ i < n, addr ≠ base + BitVec.ofNat 64 i) :
    (m.writeN base value n).read addr = m.read addr := by
  induction n generalizing m base value with
  | zero => rfl
  | succ n ih =>
    have head : addr ≠ base := by simpa using outside 0 (by omega)
    unfold Mem.writeN
    rw [ih, Mem.read_write_ne _ _ _ _ head]
    intro i hi
    rw [BitVec.add_assoc]
    change addr ≠ base + (BitVec.ofNat 64 1 + BitVec.ofNat 64 i)
    rw [← BitVec.ofNat_add]
    exact outside _ (by omega)

theorem read_written_byte (m : Mem) (base value : Address) (n i : Nat)
    (hi : i < n) (small : n ≤ 8) :
    (m.writeN base value n).read (base + BitVec.ofNat 64 i) = (value >>> (8 * i)).setWidth 8 := by
  induction n generalizing m base value i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero =>
      simp only [Nat.mul_zero, BitVec.ushiftRight_zero, BitVec.add_zero]
      unfold Mem.writeN
      rw [writeN_outside, Mem.read_write_same]
      intro j hj same
      have bad : 0#64 = BitVec.ofNat 64 (1 + j) := by
        have shifted : base = base + (BitVec.ofNat 64 1 + BitVec.ofNat 64 j) := by
          rw [← BitVec.add_assoc]
          exact same
        rw [← BitVec.ofNat_add] at shifted
        exact (BitVec.add_right_inj base).mp (by simpa only [BitVec.add_zero] using shifted)
      have natEq := congrArg BitVec.toNat bad
      change 0 = (1 + j) % 2 ^ 64 at natEq
      rw [Nat.mod_eq_of_lt (show 1 + j < 2 ^ 64 by omega)] at natEq
      omega
    | succ i =>
      have addr : base + BitVec.ofNat 64 (i + 1) = (base + 1) + BitVec.ofNat 64 i := by
        rw [BitVec.ofNat_add, BitVec.add_assoc]
        ac_rfl
      unfold Mem.writeN
      rw [addr, ih _ _ _ _ (by omega) (by omega), ← BitVec.shiftRight_add]
      congr 2
      omega

theorem readN_bit (m : Mem) (a : Address) (n byte i : Nat)
    (within : byte < n) (bit : i < 8) (word : 8 * byte + i < 64) :
    (m.readN a n).getLsbD (8 * byte + i) = (m.read (a + BitVec.ofNat 64 byte)).getLsbD i := by
  induction n generalizing a byte with
  | zero => omega
  | succ n ih =>
    rw [Mem.readN, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    cases byte with
    | zero => simp [bit, show i < 64 by omega]
    | succ byte =>
      have ge : ¬8 * (byte + 1) + i < 8 := by omega
      have sub : 8 * (byte + 1) + i - 8 = 8 * byte + i := by omega
      simp only [word, decide_true, ge, decide_false, Bool.not_false, Bool.true_and, sub,
        BitVec.getLsbD_of_ge (m.read a) _ (by omega : 8 ≤ 8 * (byte + 1) + i), Bool.or_false]
      rw [ih _ _ (by omega) (by omega), BitVec.add_assoc, show (1 : Address) = BitVec.ofNat 64 1 from rfl,
        ← BitVec.ofNat_add, Nat.add_comm 1 byte]

theorem read_write_word (m : Mem) (addr value : Address) :
    (m.writeSize .q addr value).readSize .q addr = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : 8 * (i / 8) + i % 8 = i := by omega
  have b : i / 8 < 8 := by omega
  change ((m.writeN addr value 8).readN addr 8).getLsbD i = value.getLsbD i
  calc
    ((m.writeN addr value 8).readN addr 8).getLsbD i =
        ((m.writeN addr value 8).readN addr 8).getLsbD (8 * (i / 8) + i % 8) := by rw [h]
    _ = value.getLsbD i := by
      rw [readN_bit _ _ 8 _ _ b (by omega) (by omega), read_written_byte _ _ _ 8 _ b (by decide),
        BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
      simp [show i % 8 < 8 by omega, h]

theorem read_word_unchanged {a b : Mem} (p : Address)
    (same : ∀ i < 8, a.read (p + BitVec.ofNat 64 i) = b.read (p + BitVec.ofNat 64 i)) :
    a.readSize .q p = b.readSize .q p :=
  Mem.readN_congr a b p 8 same

end Discv5.Bucket.X86_64
