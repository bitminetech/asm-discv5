import ImportedProofs.Discv5PacketEncode.Words

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Reference
open EthLib.Base.ByteOrder (ofBE toBE ofBE_lt ofBE_toBE_of_lt)

private def step (x : Nat) (zv : Nat × Nat) (i : Nat) : Nat × Nat :=
  let (z,v) := zv
  (if (x / 2 ^ (127-i)) % 2 = 1 then z ^^^ v else z,
    if v % 2 = 0 then v / 2 else v / 2 ^^^ Gcm.R)

private theorem bit (x : AES128GHASH.Block) (i : Nat) :
    x.getLsbD i = decide ((x.toNat / 2^i) % 2 = 1) := by
  have test := Nat.testBit_zero (x.toNat >>> i)
  rw [Nat.testBit_shiftRight,Nat.add_zero,Nat.shiftRight_eq_div_pow] at test
  exact test

private def unpack (p : AES128GHASH.Block × AES128GHASH.Block) := (p.1.toNat,p.2.toNat)

private theorem one_step (x z v : AES128GHASH.Block) {i : Nat} (small : i < 128) :
    step x.toNat (z.toNat,v.toNat) i =
      unpack (if x.getMsbD i then z ^^^ v else z,
        if v.getLsbD 0 then (v >>> 1) ^^^ AES128GHASH.reduction else v >>> 1) := by
  have hi : x.getMsbD i = decide ((x.toNat / 2^(127-i)) % 2 = 1) := by
    rw [BitVec.getMsbD_eq_getLsbD,decide_eq_true small,Bool.true_and,bit]
  have low : v.getLsbD 0 = decide (v.toNat % 2 = 1) := by
    rw [bit,Nat.pow_zero,Nat.div_one]
  have red : AES128GHASH.reduction.toNat = Gcm.R := by decide +kernel
  simp only [step,unpack,hi,low,decide_eq_true_eq]
  apply Prod.ext
  · split <;> simp only [BitVec.toNat_xor]
  · rcases Nat.mod_two_eq_zero_or_one v.toNat with h|h <;>
      simp [h,BitVec.toNat_xor,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,red]

private theorem rounds (x y : AES128GHASH.Block) (n : Nat) (bound : n ≤ 128) :
    (List.range n).foldl (step x.toNat) (0,y.toNat) = unpack (AES128GHASH.productState x y n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,ih (by omega),List.foldl_cons,List.foldl_nil,
      AES128GHASH.productState]
    exact one_step x _ _ bound

/-- Each of the 128 rounds matches the scalar cipher reference, including
    the conditional reduction and the MSB-first order of the input bits. -/
theorem mul_word (x y : Block) :
    word (Gcm.mul x y) = AES128GHASH.mul (word x) (word y) := by
  change word (blockOfNat ((List.range 128).foldl (step (blockToNat x)) (0,blockToNat y)).1) = _
  rw [← word_nat,← word_nat,rounds _ _ _ (Nat.le_refl _)]
  change word (blockOfNat (AES128GHASH.mul (word x) (word y)).toNat) = _
  rw [word_digits (BitVec.isLt _),BitVec.ofNat_toNat]
  rfl

end Discv5.PacketEncode
