import ImportedProofs.Discv5PacketEncodeReference

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

private theorem stream_length (cipher : Block → Block) (width blocks : Nat) (iv : Block)
    (bytes : List UInt8) (out : Array UInt8) (room : bytes.length ≤ 16 * blocks) :
    (xorKeystream.go cipher width blocks iv bytes out).size = out.size + bytes.length := by
  induction blocks generalizing iv bytes out with
  | zero => simp [xorKeystream.go,show bytes.length = 0 by omega]
  | succ n ih =>
    rw [xorKeystream.go,ih _ _ _ (by rw [List.length_drop]; omega)]
    have size (xs : List UInt8) : (out ++ xs).size = out.size + xs.length := by
      rw [← Array.length_toList,Array.toList_appendList,List.length_append,Array.length_toList]
    simp only [List.length_drop,size,List.length_zipWith,
      List.length_take,Vector.length_toList]
    omega

theorem ctr_length (cipher : Block → Block) (width : Nat) (iv : Block) (bytes : ByteArray) :
    (ctr cipher width iv bytes).size = bytes.size := by
  change (xorKeystream cipher width ((bytes.size + 15) / 16) iv bytes.data.toList).toArray.size = _
  have len : bytes.data.toList.length = bytes.size := by rw [Array.length_toList]; rfl
  rw [List.size_toArray, xorKeystream, Array.length_toList,stream_length _ _ _ _ _ _ (by omega),
    Array.size_empty,Nat.zero_add,len]

theorem mask_length (dest : NodeId) (iv : Block) (bytes : List UInt8) :
    (mask dest iv bytes).length = bytes.length := by
  unfold mask
  rw [Array.length_toList]
  change (ctr _ _ _ _).size = _
  rw [ctr_length]
  exact List.size_toArray

theorem tag_length (cipher : Block → Block) (h start : Block) (aad c : ByteArray) :
    (Gcm.tag cipher 16 h start aad c).size = 16 := by
  unfold Gcm.tag Gcm.gctr
  rw [ByteArray.size_extract,ctr_length]
  change min 16 (Gcm.ghash h (Gcm.ghashInput aad c)).toArray.size - 0 = 16
  rw [Vector.size_toArray]
  rfl

theorem valid_sizes (iv msg ad : ByteArray) (nonce : iv.size = 12)
    (bounded : msg.size ≤ 1280) (header : ad.size ≤ 470) :
    Gcm.checkLengths 16 iv msg ad = .ok () := by
  have mb : 8 * msg.size ≤ 2^39-256 := by omega
  have ab : 8 * ad.size ≤ 2^64-1 := by omega
  simp [Gcm.checkLengths,Gcm.shortTagLengths,Gcm.tagLengths,nonce,mb,ab]
  rfl

theorem encrypt_size (key : Key .aes128) (nonce : Vector UInt8 12) (msg ad : ByteArray)
    (bounded : msg.size ≤ 1280) (header : ad.size ≤ 470) :
    ∃ payload, encryptMessage key nonce msg ad = .ok payload ∧ payload.size = msg.size + 16 := by
  have valid := valid_sizes ⟨nonce.toArray⟩ msg ad nonce.size_toArray bounded header
  unfold encryptMessage Gcm.encrypt TAG_SIZE
  rw [valid]
  refine ⟨_,rfl,?_⟩
  rw [ByteArray.size_append,tag_length,Gcm.gctr,ctr_length]

end Discv5.PacketEncode
