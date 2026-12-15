import ImportedProofs.Discv5PacketEncode.Counter

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Reference
open EthLib.Base.ByteOrder (ofBE toBE ofBE_lt ofBE_toBE_of_lt)

theorem packet_cipher (key : AES128Key) :
    ciph .aes128 key = EthLib.Cryptography.Aes.cipher 10 (aes128Expand key) := rfl

theorem gctr_agrees (key : AES128Key) (nonce : GcmIv) (msg : ByteArray) :
    Gcm.gctr (ciph .aes128 key) (inc 32 (gcmJ0 nonce)) msg =
      gcmCiphertext (aes128Expand key) nonce msg := by
  rw [Gcm.gctr,mode_agrees,counter_agrees,packet_cipher]
  rfl

theorem tag_agrees (key : AES128Key) (nonce : GcmIv) (ad text : ByteArray)
    (ha : ad.size ≤ 1280) (hc : text.size ≤ 1280) :
    Gcm.tag (ciph .aes128 key) 16 (ciph .aes128 key Gcm.zeroBlock) (gcmJ0 nonce) ad text =
      ⟨(gcmTag (aes128Expand key) nonce ad text).toArray⟩ := by
  let f := ciph .aes128 key
  let h := f Gcm.zeroBlock
  let s := Gcm.ghash h (Gcm.ghashInput ad text)
  have eq : Gcm.xorBlock s (f (gcmJ0 nonce)) = gcmTag (aes128Expand key) nonce ad text := by
    rw [← digits_word (Gcm.xorBlock _ _),xor_word]
    unfold s h f
    rw [hash_word _ _ _ ha hc,packet_cipher,
      show Gcm.zeroBlock = toBE 16 0 by decide +kernel]
    rfl
  rw [Gcm.tag,single,eq]
  exact ByteArray.extract_zero_size (b := ⟨(gcmTag (aes128Expand key) nonce ad text).toArray⟩)

theorem sealed_agrees (key : AES128Key) (nonce : GcmIv) (msg ad : ByteArray)
    (bounded : msg.size ≤ 1280) (header : ad.size ≤ 470) :
    encryptMessage key nonce msg ad = .ok (gcmSeal key nonce msg ad) := by
  have valid := valid_sizes ⟨nonce.toArray⟩ msg ad nonce.size_toArray bounded header
  have text : (gcmCiphertext (aes128Expand key) nonce msg).size ≤ 1280 := by
    rw [gcmCiphertext_size]
    exact bounded
  unfold encryptMessage Gcm.encrypt TAG_SIZE
  simp only [valid,bind,Except.bind,pure,Except.pure,pre_counter,gctr_agrees,
    tag_agrees _ _ _ _ (by omega : ad.size ≤ 1280) text]
  congr 1
  apply ByteArray.ext
  rw [ByteArray.data_append]
  rfl

end Discv5.PacketEncode
