import ImportedProofs.Secp256k1Sign.DatagramWire

namespace Discv5.OnDatagram

open EthLibPacket.Networking.Discv5
open PacketDecode (masked authSize)
open MessageDecrypt (unmask)

set_option maxHeartbeats 2400000
set_option maxRecDepth 30000

theorem byte_eq {x y : ByteArray} (eq : x.data.toList = y.data.toList) : x = y :=
  ByteArray.ext (Array.toList_inj.mp eq)

theorem slice (x : ByteArray) (a b : Nat) :
    (x.extract a b).data.toList = (x.data.toList.drop a).take (b-a) := by
  rw [ByteArray.data_extract,Array.toList_extract]

theorem read_slice (x : ByteArray) (a n : Nat) (h : a+n ≤ x.size) :
    (EthLib.Base.readBytes x a n h).toList = (x.data.toList.drop a).take n := by
  apply List.ext_getElem
  · simp only [Vector.length_toList,List.length_take,List.length_drop,Array.length_toList]
    change n = min n (x.size-a)
    omega
  · intro j hj hk
    simp [EthLib.Base.readBytes,List.getElem_take,List.getElem_drop]
    rfl

variable {i : Input} {h : PacketDecode.Header} {p : List UInt8}

theorem Wire.unmasked (w : Wire i h p) (fit : 16 ≤ i.packet.size) :
    (unmask i.packet i.node fit).data.toList = h.maskingIv.toList ++ p := by
  have iv : EthLib.Base.readBytes i.packet 0 16 (by omega) = h.maskingIv := by
    apply Vector.toList_inj.mp
    rw [w.iv,read_slice,List.drop_zero]
  have key : EthLib.Base.readBytes (EthLib.Base.packBytes i.node) 0 16
      (by simp [EthLib.Base.packBytes, ByteArray.size]) = maskingKey i.node := by
    apply Vector.ext
    intro j hj
    change _ = (Vector.ofFn fun k : Fin 16 => i.node[k.val]'(by omega))[j]
    rw [Vector.getElem_ofFn]
    simp [EthLib.Base.readBytes,EthLib.Base.packBytes]
  have data : i.packet.extract 16 512 = ⟨(masked i.packet).toArray⟩ := by
    apply byte_eq
    rw [slice,List.toList_toArray]
    rfl
  rw [w.body,plaintext,PacketDecode.unmasked_agrees]
  unfold unmask
  rw [iv,key,data,ByteArray.data_append,Array.toList_append,slice,List.drop_zero,w.iv]
  rfl

theorem pair_at (p : List UInt8) (n : Nat) (hn : n+1 < p.length) :
    (p.drop n).take 2 = [p[n]!,p[n+1]!] := by
  rw [List.drop_eq_getElem_cons (by omega),List.drop_eq_getElem_cons hn,
    getElem!_pos p n (by omega), getElem!_pos p (n+1) hn]
  rfl

theorem Wire.auth_size (w : Wire i h p) :
    authSize p = 256 * p[21]!.toNat + p[22]!.toNat := by
  have len := w.size.1
  rw [authSize,pair_at _ _ (by omega),EthLibPacket.Base.ByteOrder.ofBE_eq_foldl]
  simp [Nat.mul_comm]

end Discv5.OnDatagram
