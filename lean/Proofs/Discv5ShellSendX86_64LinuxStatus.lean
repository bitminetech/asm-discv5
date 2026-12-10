import Models.Discv5ShellSendX86_64Linux

namespace Discv5.ShellSend.X86_64.Linux

open X86

def replyError : Completion → Bool
  | .accepted _ => false
  | .rejected _ => true

theorem native_reply_branch {request : Request} {reply : Completion}
    (valid : reply.Valid .linux request) (capacity : request.payload.length ≤ 1280) (flags : Flags) :
    Cc.ae.eval (Flags.sub .q (replyRegister reply) (-4095#64) flags) = replyError reply := by
  have expression (value : Val) :
      Cc.ae.eval (Flags.sub .q value (-4095#64) flags) =
        decide ((-4095#64).toNat ≤ value.toNat) := by
    simp only [Cc.eval, Flags.sub, Flags.subCF, Value.uval, Value.trunc_q, Bool.not_eq_eq_eq_not]
    change decide (value.toNat < 18446744073709547521) =
      !decide (18446744073709547521 ≤ value.toNat)
    by_cases h : value.toNat < 18446744073709547521
    · simp [h, show ¬18446744073709547521 ≤ value.toNat by omega]
    · simp [h, show 18446744073709547521 ≤ value.toNat by omega]
  rw [expression]
  cases reply with
  | accepted count =>
    have bound : count ≤ 1280 := Nat.le_trans valid capacity
    have nat : (BitVec.ofNat 64 count).toNat = count := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change decide ((-4095#64).toNat ≤ (BitVec.ofNat 64 count).toNat) = false
    rw [nat]
    change decide (18446744073709547521 ≤ count) = false
    simp [show ¬18446744073709547521 ≤ count by omega]
  | rejected errno =>
    obtain ⟨pos, range⟩ := valid
    change errno.toNat ≤ 4095 at range
    change decide ((-4095#64).toNat ≤ (-errno.toBitVec.zeroExtend 64).toNat) = true
    have value : (errno.toBitVec.zeroExtend 64).toNat = errno.toNat := by
      simp
    have neg : (-errno.toBitVec.zeroExtend 64).toNat = 2^64 - errno.toNat := by
      rw [BitVec.toNat_neg, value, Nat.mod_eq_of_lt (by omega)]
    rw [neg]
    change decide (18446744073709547521 ≤ 2^64 - errno.toNat) = true
    simp [show 18446744073709547521 ≤ 2^64 - errno.toNat by omega]

theorem negate_rejected (errno : UInt32) :
    -replyRegister (.rejected errno) = (Completion.error (.rejected errno)).toBitVec := by
  simp [replyRegister, Completion.error, BitVec.zeroExtend]

theorem portable_success {request : Request} {completion : Completion} (h : completion.Valid .linux request) :
    completion.error = 0 ↔ replyError completion = false := by
  cases completion with
  | accepted => simp [Completion.error, replyError]
  | rejected errno =>
    have pos := h.1
    simp [Completion.error, replyError]
    intro eq
    have z := congrArg UInt64.toNat eq
    have value : errno.toNat = 0 := by simpa using z
    omega

end Discv5.ShellSend.X86_64.Linux
