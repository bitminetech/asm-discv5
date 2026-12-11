import Models.Discv5ShellSendRISCV64Linux

namespace Discv5.ShellSend.RISCV64.Linux

def negativeErrnoBoundary : BitVec 64 := 0xfffffffffffff001#64

theorem nativeErrnoBoundary : ((-1 : BitVec 20) ++ 0#12).signExtend 64 + 1#64 =
    negativeErrnoBoundary := rfl

theorem acceptedBelowBoundary {count : Nat} (bounded : count ≤ 1280) :
    (reply (.accepted count)).toNat < negativeErrnoBoundary.toNat := by
  change count % (2 ^ 64) < 18446744073709547521
  have fits : count < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt fits]
  omega

theorem rejectedAboveBoundary {errno : UInt32} (positive : 0 < errno.toNat)
    (bounded : errno.toNat ≤ 4095) :
    negativeErrnoBoundary.toNat ≤ (reply (.rejected errno)).toNat := by
  change 18446744073709547521 ≤ (-(errno.toBitVec.zeroExtend 64)).toNat
  have value : (errno.toBitVec.zeroExtend 64).toNat = errno.toNat := by
    simp [BitVec.toNat_setWidth]
  rw [BitVec.toNat_neg, value]
  have fits : (2 ^ 64 - errno.toNat) < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt fits]
  omega

theorem negateReply (errno : UInt32) :
    -(reply (.rejected errno)) = errno.toBitVec.zeroExtend 64 := by
  simp [reply]

end Discv5.ShellSend.RISCV64.Linux
