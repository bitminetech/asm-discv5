import Models.Discv5ShellNowX86_64Linux
import Std.Tactic.BVDecide

namespace Discv5.ShellNow.X86_64.Linux

open X86

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

theorem dividend (sample : Discv5.ShellNow.Timespec) :
    Value.divPairU .q 0 sample.nanoseconds 1000000 =
      some (BitVec.ofNat 64 (sample.nanoseconds.toNat / 1000000),
        BitVec.ofNat 64 (sample.nanoseconds.toNat % 1000000)) := by
  have bound := sample.normalized
  have quotient : ¬sample.nanoseconds.toNat / 1000000 ≥ 2^64 := by omega
  simp [Value.divPairU, Value.dividendU, Value.uval, Size.bits, quotient]

theorem secondsProduct (sample : Discv5.ShellNow.Timespec) :
    (Value.imulPair .q sample.seconds 1000).1 =
      BitVec.ofNat 64 (sample.seconds.toNat * 1000) := by
  have bound := sample.nonnegative
  have b : sample.seconds.msb = false := by
    apply Bool.eq_false_iff.mpr
    intro set
    have large := BitVec.msb_eq_true_iff_two_mul_ge.mp set
    omega
  have mx : Value.msb .q sample.seconds = false := b
  simp only [Value.imulPair, Value.sval, mx, Bool.false_eq_true, if_false]
  have fixed : Value.msb .q 1000 = false := rfl
  simp only [fixed, Bool.false_eq_true, if_false]
  have product : (sample.seconds.toNat : Int) * 1000 < (2 : Int)^128 := by omega
  have nonneg : 0 ≤ (sample.seconds.toNat : Int) * 1000 := by omega
  have trunc64 (v : Val) : Value.trunc .q v = v := by
    unfold Value.trunc Size.mask
    bv_decide
  simp only [Value.uval, trunc64, Size.bits, BitVec.toNat_ofNat, Nat.reduceMod]
  change BitVec.ofNat 64 ((((sample.seconds.toNat : Int) * 1000) % (2^128 : Int)).toNat % 2^64) = _
  rw [Int.emod_eq_of_lt nonneg product]
  have term : ((sample.seconds.toNat : Int) * 1000).toNat = sample.seconds.toNat * 1000 := by omega
  rw [term]
  exact BitVec.eq_of_toNat_eq (by simp)

theorem resultArithmetic (sample : Discv5.ShellNow.Timespec) :
    BitVec.ofNat 64 (sample.nanoseconds.toNat / 1000000) +
      (Value.imulPair .q sample.seconds 1000).1 = Discv5.ShellNow.reference (.time sample) := by
  rw [secondsProduct, ← BitVec.ofNat_add, Nat.add_comm]
  rfl

theorem errorNonzero (errno : Nat) (positive : 0 < errno) (bounded : errno ≤ 4095) :
    (Discv5.ShellNow.Reply.error errno positive bounded).status ≠ 0#64 := by
  intro zero
  have zero' := congrArg (fun v : BitVec 64 => (-v).toNat) zero
  change (-( -(BitVec.ofNat 64 errno))).toNat = 0 at zero'
  rw [BitVec.neg_neg, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at zero'
  omega

end Discv5.ShellNow.X86_64.Linux
