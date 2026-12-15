import ImportedProofs.Discv5PacketEncode.Hash

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Reference
open EthLib.Base.ByteOrder (ofBE toBE ofBE_lt ofBE_toBE_of_lt)

theorem counter_agrees (n : Nat) (x : Block) :
    inc n x = EthLib.Cryptography.Aes.inc n x := by
  unfold inc EthLib.Cryptography.Aes.inc EthLib.Cryptography.Aes.blockToNat
  rw [block_value]
  rfl

theorem mode_agrees (cipher : Block → Block) (width : Nat) (x : Block) (input : ByteArray) :
    ctr cipher width x input = EthLib.Cryptography.Aes.ctr cipher width x input := by
  have go (n : Nat) (v : Block) (bytes : List UInt8) (out : Array UInt8) :
      xorKeystream.go cipher width n v bytes out =
        EthLib.Cryptography.Aes.xorKeystream.go cipher width n v bytes out := by
    induction n generalizing v bytes out with
    | zero => rfl
    | succ n ih =>
      rw [xorKeystream.go,EthLib.Cryptography.Aes.xorKeystream.go,counter_agrees]
      exact ih _ _ _
  unfold ctr EthLib.Cryptography.Aes.ctr xorKeystream EthLib.Cryptography.Aes.xorKeystream
  rw [go]

theorem masked (dest : NodeId) (iv : Block) (data : List UInt8) :
    mask dest iv data =
      (aes128CtrXor (aes128Expand (maskingKey dest)) iv ⟨data.toArray⟩ .full).data.toList := by
  rw [mask,mode_agrees]
  rfl

theorem pre_counter (h : Block) (nonce : GcmIv) :
    Gcm.preCounter h ⟨nonce.toArray⟩ = gcmJ0 nonce := by
  rw [Gcm.preCounter,if_pos (show (⟨nonce.toArray⟩ : ByteArray).size = 12 from nonce.size_toArray)]
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn,gcmJ0]
  by_cases small : i < 12
  · rw [if_pos small,Vector.getElem_append_left small]
    have fit : i < nonce.toArray.size := by rw [nonce.size_toArray]; exact small
    simp only [Array.getD,fit,↓reduceDIte]
    rfl
  · rw [if_neg small,Vector.getElem_append_right (by omega)] <;> try omega
    have : i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
    rcases this with rfl|rfl|rfl|rfl <;> rfl

theorem single (cipher : Block → Block) (start input : Block) :
    Gcm.gctr cipher start ⟨input.toArray⟩ =
      ⟨(Gcm.xorBlock input (cipher start)).toArray⟩ := by
  have len : (⟨input.toArray⟩ : ByteArray).size = 16 := input.size_toArray
  unfold Gcm.gctr ctr xorKeystream
  rw [len,show (16+15)/16 = 1 by decide,xorKeystream.go,xorKeystream.go]
  change (⟨((#[] ++ List.zipWith (· ^^^ ·) (input.toList.take 16) (cipher start).toList :
      Array UInt8).toList).toArray⟩ : ByteArray) = _
  rw [List.take_of_length_le (by rw [Vector.length_toList]; exact Nat.le_refl _),
    Array.toList_appendList,Array.toList_empty,List.nil_append,← Vector.toList_zipWith]
  simp only [Vector.toList, Array.toArray_toList]
  rfl

end Discv5.PacketEncode
