import ImportedProofs.Secp256k1Sign.DatagramWire

namespace Discv5.OnDatagram

open EthLibPacket.Networking.Discv5
open PacketDecode (authSize v4Auth v4_unknown v4_message v4_challenge v4_handshake handshake_short)

def AuthShape (f : UInt8) (b : List UInt8) : Authdata → Prop
  | .message id => f = 0 ∧ b.length = 32 ∧ id.toList = b
  | .whoareyou .. => f = 1 ∧ b.length = 24
  | .handshake id sig key record =>
    f = 2 ∧ 131 ≤ b.length ∧ b.length ≤ 431 ∧ b[32]! = 64 ∧ b[33]! = 33 ∧
    id.toList = b.take 32 ∧ sig.data.toList = (b.drop 34).take 64 ∧
    key.data.toList = (b.drop 98).take 33 ∧ record.data.toList = b.drop 131

set_option maxHeartbeats 2800000
set_option maxRecDepth 34000

theorem auth_shape {f : UInt8} {b : List UInt8} {a : Authdata}
    (ok : v4Auth f b = some a) : AuthShape f b a := by
  by_cases msg : f = 0
  · subst f
    rw [v4_message] at ok
    obtain ⟨id,h,rfl⟩ := Option.map_eq_some_iff.mp ok
    have eq := vector_of h
    exact ⟨rfl,by rw [← eq,Vector.length_toList],eq⟩
  by_cases who : f = 1
  · subst f
    rw [v4_challenge] at ok
    split at ok
    · rename_i size
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ok
      exact ⟨rfl,size⟩
    · contradiction
  have hs : f = 2 := by
    by_contra other
    rw [v4_unknown f b ⟨msg,who,other⟩] at ok
    contradiction
  subst f
  have size : 34 ≤ b.length := by
    by_contra short
    rw [handshake_short b (by omega)] at ok
    contradiction
  have split : b.drop 32 = b[32]! :: b[33]! :: b.drop 34 := by
    rw [List.drop_eq_getElem_cons (by omega),List.drop_eq_getElem_cons (by omega),
      getElem!_pos b 32 (by omega),getElem!_pos b 33 (by omega)]
  rw [v4_handshake _ _ _ _ split] at ok
  split at ok
  · rename_i lengths
    simp only [List.length_drop] at lengths
    obtain ⟨id,eq,rfl⟩ := Option.map_eq_some_iff.mp ok
    refine ⟨rfl,by omega,by omega,lengths.1,lengths.2.1,vector_of eq,?_,?_,?_⟩
    · exact List.toList_toArray
    · exact List.toList_toArray.trans (by rw [List.drop_drop])
    · exact List.toList_toArray.trans (by rw [List.drop_drop])
  · contradiction

variable {i : Input} {h : PacketDecode.Header} {p : List UInt8}

def bodyBytes (p : List UInt8) := (p.drop 23).take (authSize p)

theorem Wire.payload (w : Wire i h p) : 23 + authSize p ≤ p.length := by
  have len := w.size.2
  have fit := w.fits
  have limit := w.limit
  omega

theorem Wire.body_length (w : Wire i h p) : (bodyBytes p).length = authSize p := by
  have fit := w.payload
  simp only [bodyBytes,List.length_take,List.length_drop]
  omega

theorem Wire.shape (w : Wire i h p) : AuthShape p[8]! (bodyBytes p) h.authdata :=
  auth_shape w.auth

end Discv5.OnDatagram
