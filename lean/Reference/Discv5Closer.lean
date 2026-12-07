import Std

namespace Discv5.Reference.Closer

abbrev NodeId := BitVec 256

/-- The inputs encode node IDs with the first byte most significant. The left
candidate wins exactly when its unsigned XOR distance is smaller. A tie loses. -/
def compare (left right target : NodeId) : BitVec 64 :=
  if (left ^^^ target).ult (right ^^^ target) then 1 else 0

/-- Pack the relevant words in network order, indexed by increasing address. -/
def pack {width : Nat} (word : Nat → BitVec width) (index : Nat) : (count : Nat) → BitVec (width * count)
  | 0 => 0
  | count + 1 => (word index ++ pack word (index + 1) count).cast
      (by rw [Nat.mul_succ]; omega)

/-- A word-at-a-time comparison. A shared XOR mask cancels in the equality
predicate controlling whether to inspect the next word. -/
def scan {width : Nat} (left right mask : Nat → BitVec width) (index : Nat) : Nat → BitVec 64
  | 0 => 0
  | count + 1 =>
    if left index = right index then scan left right mask (index + 1) count
    else if (left index ^^^ mask index).ult (right index ^^^ mask index) then 1 else 0

theorem xor_right_inj {width : Nat} (left right mask : BitVec width) :
    left ^^^ mask = right ^^^ mask ↔ left = right := by
  constructor
  · intro same
    simpa [BitVec.xor_assoc] using congrArg (fun word => word ^^^ mask) same
  · intro same
    exact congrArg (fun word => word ^^^ mask) same

private theorem append_value {hi lo : Nat} (x : BitVec hi) (y : BitVec lo) :
    (x ++ y).toNat = x.toNat * 2^lo + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

private theorem append_below {hi lo : Nat} (a b : BitVec hi) (x y : BitVec lo) :
    (a ++ x).toNat < (b ++ y).toNat ↔ a.toNat < b.toNat ∨ (a = b ∧ x.toNat < y.toNat) := by
  rw [append_value, append_value]
  have step (p q : Nat) (ordered : p < q) : p * 2^lo + 2^lo ≤ q * 2^lo := by
    have bound := Nat.mul_le_mul_right (2^lo) (show p + 1 ≤ q by omega)
    simpa [Nat.add_mul] using bound
  by_cases equal : a = b
  · subst b
    simp
  · have unequal : a.toNat ≠ b.toNat := fun h => equal (BitVec.eq_of_toNat_eq h)
    have xSafe := x.isLt
    have ySafe := y.isLt
    simp only [equal, false_and, or_false]
    constructor
    · intro h
      by_cases ordered : a.toNat < b.toNat
      · exact ordered
      · have bound := step b.toNat a.toNat (by omega)
        omega
    · intro h
      have bound := step a.toNat b.toNat h
      omega

theorem scan_correct {width : Nat} (left right mask : Nat → BitVec width) (index count : Nat) :
    scan left right mask index count =
      if (pack left index count ^^^ pack mask index count).ult
           (pack right index count ^^^ pack mask index count) then 1 else 0 := by
  induction count generalizing index with
  | zero => simp [scan, pack, BitVec.ult]
  | succ n ih =>
    simp only [scan, pack, BitVec.xor_cast, BitVec.xor_append, BitVec.ult, BitVec.toNat_cast,
      decide_eq_true_eq, append_below, xor_right_inj]
    by_cases equal : left index = right index
    · rw [if_pos equal, ih]
      simp [equal, BitVec.ult]
    · simp [equal]

theorem compare_words (left right mask : Nat → BitVec 64) :
    compare (pack left 0 4) (pack right 0 4) (pack mask 0 4) = scan left right mask 0 4 :=
  (scan_correct left right mask 0 4).symm

theorem compare_bytes (left right mask : Nat → BitVec 8) :
    compare (pack left 0 32) (pack right 0 32) (pack mask 0 32) = scan left right mask 0 32 :=
  (scan_correct left right mask 0 32).symm

theorem scan_congr {width : Nat} (a b mask a' b' mask' : Nat → BitVec width) (i n : Nat)
    (words : ∀ j, i ≤ j → j < i + n → a j = a' j ∧ b j = b' j ∧ mask j = mask' j) :
    scan a b mask i n = scan a' b' mask' i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    obtain ⟨aEq, bEq, maskEq⟩ := words i (by omega) (by omega)
    rw [scan, scan, aEq, bEq, maskEq, ih (i + 1) (fun j lo hi => words j (by omega) (by omega))]

end Discv5.Reference.Closer
