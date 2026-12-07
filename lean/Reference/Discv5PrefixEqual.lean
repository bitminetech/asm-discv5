import Reference.Discv5ByteEqual

namespace Discv5.Reference

/-- Number of bytes that contain the requested most-significant-bit-first prefix. -/
def prefixBytes (bits : Nat) : Nat :=
  bits / 8 + if bits % 8 = 0 then 0 else 1

/-- Compare every complete byte and the requested high bits of the last byte. -/
def prefixEqual (left right : Nat → BitVec 8) (bits : Nat) : BitVec 64 :=
  if byteEqual left right (bits / 8) = 1 &&
      (bits % 8 == 0 ||
        (left (bits / 8) >>> (8 - bits % 8)) ==
          (right (bits / 8) >>> (8 - bits % 8))) then 1 else 0

theorem prefixEqual_eq_one_iff (left right : Nat → BitVec 8) (bits : Nat) :
    prefixEqual left right bits = 1 ↔
      (∀ i, i < bits / 8 → left i = right i) ∧
      (bits % 8 = 0 ∨
        left (bits / 8) >>> (8 - bits % 8) = right (bits / 8) >>> (8 - bits % 8)) := by
  by_cases whole : bits % 8 = 0
  · simpa [prefixEqual, whole] using
      (byteEqual_eq_one_iff left right (bits / 8))
  · simp [prefixEqual, whole]
    rw [show (1#64) = (1 : BitVec 64) from rfl, byteEqual_eq_one_iff]
    simp

end Discv5.Reference
