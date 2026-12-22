import ImportedProofs.Secp256k1Sign.DatagramSlices

namespace Discv5.OnDatagram

open EthLibPacket.Networking.Discv5
open PacketDecode (authSize)

set_option maxHeartbeats 2400000

variable {i : Input} {h : PacketDecode.Header} {p : List UInt8}

theorem Wire.body_eq (w : Wire i h p) :
    (opening h).associated.data.toList.drop 39 = bodyBytes p := by
  change h.associated.toArray.toList.drop (16+23) = _
  rw [List.toList_toArray,w.aad,drop_head,List.drop_take,Nat.add_sub_cancel_left]
  rfl

theorem Wire.field (w : Wire i h p) (a n : Nat) :
    ((opening h).associated.extract (39+a) (39+a+n)).data.toList =
      ((bodyBytes p).drop a).take n := by
  rw [slice,← w.body_eq,List.drop_drop,Nat.add_sub_cancel_left]

theorem Wire.sender (w : Wire i h p) {id : NodeId} (msg : h.authdata = .message id) :
    id.toList = ((opening h).associated.extract 39 71).data.toList := by
  have spec := w.shape
  rw [msg,AuthShape] at spec
  have field := w.field 0 32
  rw [List.drop_zero,List.take_of_length_le (Nat.le_of_eq spec.2.1)] at field
  exact spec.2.2.trans field.symm

theorem Wire.fields (w : Wire i h p) {id : NodeId} {sig key record : ByteArray}
    (hs : h.authdata = .handshake id sig key record) :
    let a := (opening h).associated
    id.toList = (a.extract 39 71).data.toList ∧
    sig.data.toList = (a.extract 73 137).data.toList ∧
    key.data.toList = (a.extract 137 170).data.toList ∧ record = a.extract 170 a.size := by
  have spec := w.shape
  rw [hs,AuthShape] at spec
  obtain ⟨_,_,_,_,_,src,sign,ephemeral,enr⟩ := spec
  have first := w.field 0 32
  rw [List.drop_zero] at first
  refine ⟨src.trans first.symm,sign.trans (w.field 34 64).symm,
    ephemeral.trans (w.field 98 33).symm,byte_eq ?_⟩
  rw [enr,← w.body_eq,List.drop_drop,slice]
  rw [List.take_of_length_le (by simp only [List.length_drop,Array.length_toList]; exact Nat.le_refl _)]

end Discv5.OnDatagram
