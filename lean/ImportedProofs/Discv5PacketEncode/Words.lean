import ImportedProofs.Discv5PacketEncode.Finish
import Reference.AES128GCMAE
import EthLib.Base.Proofs.ByteOrder

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Reference
open EthLib.Base.ByteOrder (ofBE toBE ofBE_lt ofBE_toBE_of_lt)

/-- Read a Packet block in the native GHASH convention, most significant byte first. -/
abbrev word (x : Block) : AES128GHASH.Block := gcmBlockValue x

theorem block_value (x : Block) : blockToNat x = ofBE x.toList := by
  rw [blockToNat,EthLibPacket.Base.ByteOrder.ofBE_eq_foldl,EthLib.Base.ByteOrder.ofBE_eq_foldl]

theorem word_nat (x : Block) : (word x).toNat = blockToNat x := by
  have small : ofBE x.toList < 2^128 := by
    have h := ofBE_lt x.toList
    rw [Vector.length_toList] at h
    exact h
  rw [word,gcmBlockValue,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small,block_value]

theorem word_digits {n : Nat} (small : n < 2^128) :
    word (blockOfNat n) = BitVec.ofNat 128 n := by
  change BitVec.ofNat 128 (ofBE (toBE 16 n).toList) = _
  rw [ofBE_toBE_of_lt small]

theorem digits_word (x : Block) : toBE 16 (word x).toNat = x := by
  rw [word_nat,block_value]
  exact Vector.toList_inj.mp
    (EthLib.Base.ByteOrder.toList_toBE_ofBE_of_length x.length_toList)

theorem word_injective {x y : Block} (h : word x = word y) : x = y :=
  (digits_word x).symm.trans (by rw [h,digits_word])

private theorem xor_shift (a b k : Nat) : (a ^^^ b) >>> k = (a >>> k) ^^^ (b >>> k) := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_shiftRight,Nat.testBit_xor]

theorem xor_digits (a b : Nat) :
    Gcm.xorBlock (toBE 16 a) (toBE 16 b) = toBE 16 (a ^^^ b) := by
  apply Vector.ext
  intro i h
  rw [Gcm.xorBlock,EthLibPacket.Base.xorBytes,Vector.getElem_zipWith,
    EthLib.Base.ByteOrder.toBE_eq_reverse_toLE,EthLib.Base.ByteOrder.toBE_eq_reverse_toLE,
    EthLib.Base.ByteOrder.toBE_eq_reverse_toLE,Vector.getElem_reverse,Vector.getElem_reverse,
    Vector.getElem_reverse]
  simp only [EthLib.Base.ByteOrder.toLE,Vector.getElem_ofFn,xor_shift,UInt8.ofNat_xor]

theorem xor_word (x y : Block) :
    word (Gcm.xorBlock x y) = word x ^^^ word y := by
  have digits := xor_digits (word x).toNat (word y).toNat
  rw [digits_word,digits_word,← BitVec.toNat_xor] at digits
  rw [digits]
  change word (blockOfNat _) = _
  rw [word_digits (BitVec.isLt _),BitVec.ofNat_toNat]
  rfl

theorem zero_word : word Gcm.zeroBlock = 0 := by decide +kernel

end Discv5.PacketEncode
