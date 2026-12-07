import Models.Discv5LogDistanceRISCV64Replay
import Proofs.Discv5LogDistanceEthLib

namespace Discv5.LogDistance.RISCV64

open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem shiftDown_bitLength {w : Nat} (value : BitVec w) :
    bitLength (value >>> 1) = bitLength value - 1 := by
  have partialLength (k : Nat) :
      bitLengthUpTo (value >>> 1) k = bitLengthUpTo value (k + 1) - 1 := by
    induction k with
    | zero =>
      have h := bitLength_bound value 1
      change 0 = bitLengthUpTo value 1 - 1
      omega
    | succ k ih =>
      rw [bitLengthUpTo, bitLengthUpTo, BitVec.getLsbD_ushiftRight]
      by_cases bit : value.getLsbD (k + 1) = true
      · simp [bit, Nat.add_comm 1 k]
      · simp [bit, ih, Nat.add_comm 1 k]
  rw [bitLength, partialLength]
  change bitLengthUpTo value (w + 1) - 1 = bitLengthUpTo value w - 1
  rw [bitLengthUpTo, BitVec.getLsbD_of_ge value w (Nat.le_refl _)]
  rfl

theorem extend_shiftDown (value : BitVec 8) :
    value.zeroExtend 64 >>> 1 = (value >>> 1).zeroExtend 64 := by
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_ushiftRight (by decide : 8 ≤ 64)]

private theorem bitLength_cast {w v : Nat} (h : w = v) (value : BitVec w) :
    bitLength (value.cast h) = bitLength value := by subst v; rfl

private theorem cast_xor {w v : Nat} (h : w = v) (x y : BitVec w) :
    x.cast h ^^^ y.cast h = (x ^^^ y).cast h := by subst v; rfl

private theorem cast_setWidth {w v : Nat} (h : w = v) (value : BitVec w) :
    value.setWidth v = value.cast h := by subst v; simp [BitVec.setWidth_eq]

theorem byteDistance_reference (mapping : LinuxMapping) (a b : Address) :
    byteDistance (differingByte mapping a b) 0 32 = reference (readNodeId mapping a) (readNodeId mapping b) := by
  have prefix_eq (i n : Nat) :
      byteDistance (differingByte mapping a b) i n =
        bitLength (nodePrefix mapping a i n ^^^ nodePrefix mapping b i n) := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      have size : 8 + n * 8 = (n + 1) * 8 := by omega
      rw [byteDistance, nodePrefix, nodePrefix, cast_setWidth size, cast_setWidth size, cast_xor,
        bitLength_cast, BitVec.xor_append, bitLength_append]
      simp [differingByte, ih, Nat.mul_comm]
  rw [reference_as_bits]
  exact prefix_eq 0 32

end Discv5.LogDistance.RISCV64
