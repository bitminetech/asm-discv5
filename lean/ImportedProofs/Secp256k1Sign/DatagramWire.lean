import ImportedProofs.Secp256k1Sign.DatagramStorage
import Reference.Discv5PacketDecodeLayout
import ImportedProofs.Discv5MessageDecrypt.Reference

namespace Discv5.OnDatagram

open EthLibPacket.Networking.Discv5
open EthLibPacket.Cryptography.Aes (Block)
open PacketDecode (authSize masked decodeClear v4Auth)

theorem vector_of {n : Nat} {bytes : List UInt8} {v : Vector UInt8 n}
    (h : Authdata.vectorOf n bytes = some v) : v.toList = bytes := by
  by_cases size : bytes.length = n
  · obtain ⟨u,same,eq⟩ := PacketDecode.vectorOf_exists size
    cases Option.some.inj (h.symm.trans same)
    exact eq
  rw [PacketDecode.vectorOf_none size] at h
  contradiction

def plaintext (i : Input) (h : PacketDecode.Header) := mask i.node h.maskingIv (masked i.packet)

structure Wire (i : Input) (h : PacketDecode.Header) (p : List UInt8) : Prop where
  range : 63 ≤ i.packet.size ∧ i.packet.size ≤ 1280
  iv : h.maskingIv.toList = i.packet.data.toList.take 16
  body : p = plaintext i h
  size : 47 ≤ p.length ∧ p.length = min 496 (i.packet.size-16)
  protocol : p.take 6 = PROTOCOL_ID
  version : (p.drop 6).take 2 ≠ [0,0]
  nonce : h.nonce.toList = (p.drop 9).take 12
  fits : 39 + authSize p ≤ i.packet.size
  limit : authSize p ≤ 473
  minimum : p[8]! ≠ 1 → 87 ≤ i.packet.size
  auth : v4Auth p[8]! ((p.drop 23).take (authSize p)) = some h.authdata
  aad : h.associated = h.maskingIv.toList ++ p.take (23 + authSize p)

set_option maxHeartbeats 2800000
set_option maxRecDepth 24000

theorem wire_of_decode {i : Input} {h : PacketDecode.Header}
    (ok : PacketDecode.reference i.node i.packet = some h) : Wire i h (plaintext i h) := by
  unfold PacketDecode.reference at ok
  split at ok
  · contradiction
  rename_i size
  change ¬(i.packet.size < 63 ∨ 1280 < i.packet.size) at size
  cases iv : Authdata.vectorOf 16 (i.packet.data.toList.take 16) with
  | none => simp [iv] at ok
  | some v =>
    simp only [iv] at ok
    let p := mask i.node v (masked i.packet)
    have width := PacketDecode.decoded_size i.node v i.packet (by omega)
    change 47 ≤ p.length ∧ _ at width
    change decodeClear i.packet.size v p = some h at ok
    have id : p.take 6 = PROTOCOL_ID := by
      by_contra bad
      simp [decodeClear,bad] at ok
    have ver : (p.drop 6).take 2 ≠ [0,0] := by
      intro bad
      simp [decodeClear,id,bad] at ok
    have flag : p[8]? = some p[8]! := by
      rw [getElem?_pos _ _ (by omega),getElem!_pos _ _ (by omega)]
    obtain ⟨n,nonce,bytes⟩ := PacketDecode.vectorOf_exists
      (show ((p.drop 9).take 12).length = 12 by simp only [List.length_take,List.length_drop]; omega)
    rw [PacketDecode.decodeClear_after_static _ _ _ id ver flag nonce] at ok
    split at ok
    · contradiction
    rename_i good
    obtain ⟨auth,success,eq⟩ := Option.map_eq_some_iff.mp ok
    subst h
    change Wire i _ p
    refine ⟨by omega,vector_of iv,rfl,width,id,ver,bytes,by omega,by omega,?_,success,rfl⟩
    exact fun ne => Nat.le_of_not_lt (fun small => good (.inl ⟨ne,small⟩))

end Discv5.OnDatagram
