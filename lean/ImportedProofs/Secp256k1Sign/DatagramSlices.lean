import ImportedProofs.Secp256k1Sign.DatagramPlain
import ImportedProofs.Secp256k1Sign.DatagramAuth

namespace Discv5.OnDatagram

open PacketDecode (authSize)
open MessageDecrypt (unmask)

set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

theorem drop_head (iv : Vector UInt8 16) (p : List UInt8) (n : Nat) :
    (iv.toList ++ p).drop (16+n) = p.drop n := by
  rw [← List.drop_drop,show (iv.toList ++ p).drop 16 = p by
    simpa only [Vector.length_toList] using List.drop_left (l₁ := iv.toList) (l₂ := p)]

theorem get_byte {x : ByteArray} {i : Nat} (h : i < x.data.toList.length) :
    x[i]! = x.data.toList[i]! := by
  rw [getElem!_pos x.data.toList i h,Array.getElem_toList]
  rw [getElem!_pos x i (by simpa only [Array.length_toList] using h)]
  rfl

theorem byte_head (iv : Vector UInt8 16) (p : List UInt8) (n : Nat) (h : n < p.length) :
    (iv.toList ++ p)[16+n]! = p[n]! := by
  rw [getElem!_pos _ _ (by simp only [List.length_append,Vector.length_toList]; omega),
    List.getElem_append_right (by simp),getElem!_pos p n h]
  simp only [Vector.length_toList,Nat.add_sub_cancel_left]

variable {i : Input} {h : PacketDecode.Header} {p : List UInt8} {clear : ByteArray}

def opening (h : PacketDecode.Header) : MessageDecrypt.Header :=
  ⟨⟨h.associated.toArray⟩,h.nonce⟩

structure Clear (h : PacketDecode.Header) (p : List UInt8) (clear : ByteArray) : Prop where
  list : clear.data.toList = h.maskingIv.toList ++ p

theorem Clear.size (c : Clear h p clear) : clear.size = 16 + p.length := by
  change clear.data.size = _
  rw [← Array.length_toList,c.list,List.length_append,Vector.length_toList]

theorem Clear.byte (c : Clear h p clear) (n : Nat) (hn : n < p.length) :
    clear[16+n]! = p[n]! := by
  rw [get_byte (by rw [c.list,List.length_append,Vector.length_toList]; omega),
    c.list,byte_head _ _ _ hn]

theorem Clear.field (c : Clear h p clear) (a n : Nat) :
    (clear.extract (16+a) (16+a+n)).data.toList = (p.drop a).take n := by
  rw [slice,c.list,drop_head,Nat.add_sub_cancel_left]

theorem Clear.width (c : Clear h p clear) (w : Wire i h p) :
    256 * clear[37]!.toNat + clear[38]!.toNat = authSize p := by
  have len := w.size.1
  rw [w.auth_size]
  exact congrArg₂ (fun x y : UInt8 => 256*x.toNat+y.toNat) (c.byte 21 (by omega)) (c.byte 22 (by omega))

theorem Clear.associated (c : Clear h p clear) (w : Wire i h p) :
    (opening h).associated = clear.extract 0 (39 + authSize p) := by
  apply byte_eq
  rw [slice,c.list,List.drop_zero,Nat.sub_zero,List.take_append,Vector.length_toList,
    List.take_of_length_le (by rw [Vector.length_toList]; omega),
    show 39 + authSize p - 16 = 23 + authSize p by omega]
  change h.associated.toArray.toList = _
  rw [List.toList_toArray,w.aad]

theorem Clear.nonce (c : Clear h p clear) (w : Wire i h p) (fit : 25+12 ≤ clear.size) :
    (opening h).nonce = EthLib.Base.readBytes clear 25 12 fit := by
  apply Vector.toList_inj.mp
  rw [read_slice,c.list]
  change h.nonce.toList = ((h.maskingIv.toList ++ p).drop (16+9)).take 12
  rw [drop_head,w.nonce]

end Discv5.OnDatagram
