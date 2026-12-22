import ImportedProofs.Secp256k1Sign.DatagramSlices
import Reference.Discv5PacketDecodeBounds

namespace Discv5.OnDatagram

open Arm64 (Memory)
open Crypto.HMACSHA256 (EncodedByteList)
open EthLibPacket.Networking.Discv5 (Authdata)
open RecordBuild.Change (window)

set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

def Octets (m : Memory) (p : Word) (bytes : List UInt8) :=
  ∀ j (hj : j < bytes.length), m.read8 (p + BitVec.ofNat 64 j) = bytes[j].toBitVec

def AuthBytes (m : Memory) (p : Word) : Authdata → Prop
  | .message id => Octets m (p+40) id.toList
  | .whoareyou nonce seq => Octets m (p+72) nonce.toList ∧ m.read64 (p+88) = seq.toBitVec
  | .handshake id sig key record =>
    Octets m (p+40) id.toList ∧ Octets m (p+96) sig.data.toList ∧
    Octets m (p+160) key.data.toList ∧ EncodedByteList m (p+200) ⟨324,24,record⟩

structure HeaderBytes (m : Memory) (p : Word) (h : PacketDecode.Header) : Prop where
  iv : Octets m p h.maskingIv.toList
  nonce : Octets m (p+16) h.nonce.toList
  flag : m.read64 (p+32) = h.authdata.flag.toBitVec.zeroExtend 64
  auth : AuthBytes m p h.authdata
  associated : EncodedByteList m (p+528) ⟨536,24,(opening h).associated⟩

def readHeader (m : Memory) (p : Word) : Vector UInt8 1064 :=
  Vector.ofFn fun k => UInt8.ofBitVec (window m.read8 p k.val)

variable {m : Memory} {p : Word} {h : PacketDecode.Header}

theorem readHeader_slice (a n : Nat) (bs : List UInt8) (size : bs.length = n)
    (fit : a+n ≤ 1064) (bytes : Octets m (p + BitVec.ofNat 64 a) bs) :
    ((readHeader m p).toList.drop a).take n = bs := by
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,Vector.length_toList]
    omega
  · intro j hj hj'
    have atByte := bytes j hj'
    rw [BitVec.add_assoc,← BitVec.ofNat_add] at atByte
    simp [readHeader,window,atByte]

end Discv5.OnDatagram
