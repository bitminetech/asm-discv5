import ImportedProofs.Secp256k1PublicKey.Reference

namespace Discv5.Imported.Secp256k1PublicKey

abbrev Limb := BitVec 64

def keyWord (a b c d : Limb) : BitVec 256 :=
  ((d ++ c) ++ b) ++ a

def orderWord : BitVec 256 := BitVec.ofNat 256 order

def limbOr (a b c d : Limb) : Limb :=
  (a ||| b) ||| (c ||| d)

/-- RV64's carry chain combines the borrow of the subtraction with the
borrow of subtracting the preceding borrow from the wrapped difference. -/
def borrowStep (a b : Limb) (borrow : Bool) : Bool :=
  a.ult b || (a - b).ult ((BitVec.ofBool borrow).zeroExtend 64)

theorem borrowStep_lex (a b : Limb) (borrow : Bool) :
    borrowStep a b borrow = (a.ult b || (decide (a = b) && borrow)) := by
  unfold borrowStep
  rw [BitVec.ult_eq_decide, BitVec.ult_eq_decide]
  by_cases h : a.toNat < b.toNat
  · simp [h]
  · have le : b ≤ a := by simpa only [BitVec.le_def] using Nat.le_of_not_gt h
    rw [BitVec.toNat_sub_of_le le]
    have eq : a = b ↔ a.toNat = b.toNat := BitVec.toNat_inj.symm
    cases borrow
    · simp [h]
    · simp only [h, decide_false, Bool.false_or, Bool.and_true]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      change a.toNat - b.toNat < 1 ↔ a = b
      rw [eq]
      omega

def belowOrder (a b c d : Limb) : Bool :=
  borrowStep d 0xffffffffffffffff
    (borrowStep c 0xfffffffffffffffe
      (borrowStep b 0xbaaedce6af48a03b (a.ult 0xbfd25e8cd0364141)))

theorem append_value {w n : Nat} (high : BitVec w) (low : BitVec n) :
    (high ++ low).toNat = high.toNat * 2^n + low.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt low.isLt, Nat.shiftLeft_eq]

theorem belowOrder_correct (a b c d : Limb) :
    belowOrder a b c d = (keyWord a b c d).ult orderWord := by
  simp only [belowOrder, borrowStep_lex, keyWord, BitVec.ult_eq_decide, append_value]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ← BitVec.toNat_inj]
  change
    (d.toNat < 0xffffffffffffffff ∨ (d.toNat = 0xffffffffffffffff ∧
      (c.toNat < 0xfffffffffffffffe ∨ (c.toNat = 0xfffffffffffffffe ∧
        (b.toNat < 0xbaaedce6af48a03b ∨ (b.toNat = 0xbaaedce6af48a03b ∧
          a.toNat < 0xbfd25e8cd0364141)))))) ↔
      ((d.toNat * 2^64 + c.toNat) * 2^64 + b.toNat) * 2^64 + a.toNat < order
  have ha : a.toNat < 2^64 := a.isLt
  have hb : b.toNat < 2^64 := b.isLt
  have hc : c.toNat < 2^64 := c.isLt
  unfold order
  omega

theorem limbOr_zero_iff (a b c d : Limb) :
    limbOr a b c d = 0#64 ↔ keyWord a b c d = 0#256 := by
  rw [limbOr, BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff]
  simp only [keyWord, ← BitVec.toNat_inj, append_value]
  change (a.toNat = 0 ∧ b.toNat = 0) ∧ (c.toNat = 0 ∧ d.toNat = 0) ↔
    ((d.toNat * 2^64 + c.toNat) * 2^64 + b.toNat) * 2^64 + a.toNat = 0
  omega

def armValid (a b c d : Limb) : Bool :=
  !((if belowOrder a b c d then limbOr a b c d else 0) == 0)

def x86Valid (a b c d : Limb) : Bool :=
  !((limbOr a b c d &&& (if belowOrder a b c d then BitVec.allOnes 64 else 0)) == 0)

def riscvValid (a b c d : Limb) : Bool :=
  belowOrder a b c d && !(limbOr a b c d == 0)

theorem armValid_eq_riscvValid (a b c d : Limb) :
    armValid a b c d = riscvValid a b c d := by
  cases h : belowOrder a b c d <;> simp [armValid, riscvValid, h]

theorem x86Valid_eq_riscvValid (a b c d : Limb) :
    x86Valid a b c d = riscvValid a b c d := by
  cases h : belowOrder a b c d
  · simp [x86Valid, riscvValid, h]
  · simp only [x86Valid, riscvValid, h, if_true, BitVec.and_allOnes, Bool.true_and]

theorem riscvValid_correct (a b c d : Limb) :
    riscvValid a b c d = true ↔ validScalar (keyWord a b c d).toNat := by
  have orderValue : orderWord.toNat = order := by decide +kernel
  change (belowOrder a b c d && !(limbOr a b c d == 0#64)) = true ↔ _
  rw [Bool.and_eq_true, belowOrder_correct, BitVec.ult_eq_decide, decide_eq_true_eq, orderValue,
    Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, limbOr_zero_iff]
  have h : keyWord a b c d = 0#256 ↔ (keyWord a b c d).toNat = 0 := by
    rw [← BitVec.toNat_inj]
    rfl
  rw [h, validScalar]
  omega

theorem armValid_correct (a b c d : Limb) :
    armValid a b c d = true ↔ validScalar (keyWord a b c d).toNat := by
  rw [armValid_eq_riscvValid, riscvValid_correct]

theorem x86Valid_correct (a b c d : Limb) :
    x86Valid a b c d = true ↔ validScalar (keyWord a b c d).toNat := by
  rw [x86Valid_eq_riscvValid, riscvValid_correct]

end Discv5.Imported.Secp256k1PublicKey
