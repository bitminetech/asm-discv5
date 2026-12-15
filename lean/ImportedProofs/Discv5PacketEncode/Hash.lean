import ImportedProofs.Discv5PacketEncode.Multiply

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Reference
open EthLib.Base.ByteOrder (ofBE toBE ofBE_lt ofBE_toBE_of_lt)

private def chunk (data : ByteArray) (j : Nat) : Block :=
  Vector.ofFn fun i => EthLibPacket.Base.byteAtOrZero data (16*j + i.val)

private theorem padding (data : ByteArray) (j : Nat) :
    (chunk data j).toList = AES128GHASH.paddedBytes data (16*j) := by
  apply List.ext_getElem
  · simp [AES128GHASH.paddedBytes]
  · intro i ha hb
    simp only [chunk,Vector.getElem_toList,Vector.getElem_ofFn,AES128GHASH.paddedBytes,
      List.getElem_map,List.getElem_range,EthLibPacket.Base.byteAtOrZero]
    split
    · rename_i fit
      rw [getElem?_pos data _ fit]
      rfl
    · rename_i outside
      rw [getElem?_neg data _ outside]
      rfl

private def absorb (h s b : Block) := Gcm.mul (Gcm.xorBlock s b) h

theorem update (s h : Block) (data : ByteArray) :
    word ((Gcm.blocksOf data).foldl (absorb h) s) =
      AES128GHASH.ethUpdate (word s) (word h) data := by
  suffices ∀ (indices : List Nat) (start : Block),
      word ((indices.map (chunk data)).foldl (absorb h) start) =
        indices.foldl (fun y j => AES128GHASH.mul (y ^^^ AES128GHASH.ethPaddedBlock data (16*j))
          (word h)) (word start) from this _ s
  intro indices
  induction indices with
  | nil => intro start; rfl
  | cons j rest ih =>
    intro start
    have eq : word (chunk data j) = AES128GHASH.ethPaddedBlock data (16*j) := by
      rw [word,gcmBlockValue,padding]
      rfl
    rw [List.map_cons,List.foldl_cons,List.foldl_cons,ih,absorb,mul_word,xor_word,eq]

theorem lengths (a c : Nat) (ha : a ≤ 1280) (hc : c ≤ 1280) :
    word (blockOfNat (8*a*2^64 + 8*c)) = gcmBlockValue (gcmLengths a c) := by
  rw [word_digits (by omega),gcmLengths,gcmBlockValue,Vector.toList_append,
    EthLib.Base.ByteOrder.ofBE_append,Vector.length_toList,
    ofBE_toBE_of_lt (by omega),ofBE_toBE_of_lt (by omega)]

theorem hash_word (h : Block) (a c : ByteArray) (ha : a.size ≤ 1280) (hc : c.size ≤ 1280) :
    word (Gcm.ghash h (Gcm.ghashInput a c)) =
      let u := AES128GHASH.ethUpdate 0 (word h) a
      let v := AES128GHASH.ethUpdate u (word h) c
      AES128GHASH.mul (v ^^^ gcmBlockValue (gcmLengths a.size c.size)) (word h) := by
  change word ((Gcm.ghashInput a c).foldl (absorb h) Gcm.zeroBlock) = _
  rw [Gcm.ghashInput,List.foldl_append,List.foldl_append,List.foldl_cons,List.foldl_nil,
    absorb,mul_word,xor_word,update,update,zero_word,lengths _ _ ha hc]

end Discv5.PacketEncode
