import ImportedProofs.Secp256k1Sign.DatagramHeader

namespace Discv5.OnDatagram

open Arm64 (Memory)
open Crypto.HMACSHA256 (EncodedByteList)
open RecordBuild.Change (window)

set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
attribute [local irreducible] Memory.read8 Memory.read64 Memory.write64

def SameHeader (m n : Memory) (p : Word) :=
  ∀ j < 1064, window n.read8 p j = window m.read8 p j

variable {m n : Memory} {p : Word} {h : PacketDecode.Header}

theorem SameHeader.word (same : SameHeader m n p) (a : Nat) (ha : a+8 ≤ 1064) :
    n.read64 (p + BitVec.ofNat 64 a) = m.read64 (p + BitVec.ofNat 64 a) := by
  apply read64_from_bytes
  intro j
  rw [Action.littleByte,Crypto.HMACSHA256.ARM64.read64_byte]
  simpa only [window,BitVec.ofNat_add,← BitVec.add_assoc] using same (a+j.val) (by omega)

theorem SameHeader.octets (same : SameHeader m n p) (a : Nat) {bs : List UInt8}
    (old : Octets m (p + BitVec.ofNat 64 a) bs) (fit : a+bs.length ≤ 1064) :
    Octets n (p + BitVec.ofNat 64 a) bs := by
  intro j hj
  refine Eq.trans ?_ (old j hj)
  simpa only [window,BitVec.ofNat_add,← BitVec.add_assoc] using same (a+j) (by omega)

theorem SameHeader.buffer (same : SameHeader m n p) (a cap : Nat) (bs : ByteArray)
    (old : EncodedByteList m (p + BitVec.ofNat 64 a) ⟨cap,24,bs⟩)
    (fit : a+24+bs.size ≤ 1064) :
    EncodedByteList n (p + BitVec.ofNat 64 a) ⟨cap,24,bs⟩ := by
  obtain ⟨size,start,count,payload⟩ := old
  have at8 := same.word (a+8) (by omega)
  have at16 := same.word (a+16) (by omega)
  simp only [BitVec.ofNat_add,← BitVec.add_assoc] at at8 at16
  refine ⟨(same.word a (by omega)).trans size,at8.trans start,at16.trans count,?_⟩
  intro j
  have hj : j.val < bs.size := j.isLt
  refine Eq.trans ?_ (payload j)
  change window n.read8 (p + BitVec.ofNat 64 a) (24+j.val) =
    window m.read8 (p + BitVec.ofNat 64 a) (24+j.val)
  simpa only [window,BitVec.ofNat_add,← BitVec.add_assoc] using same (a+(24+j.val)) (by omega)

theorem HeaderBytes.preserved (old : HeaderBytes m p h) (same : SameHeader m n p)
    (fit : h.Bounds) : HeaderBytes n p h := by
  refine ⟨?_,same.octets 16 old.nonce (by simp),
    (same.word 32 (by decide)).trans old.flag,?_,same.buffer 528 536 _ old.associated ?_⟩
  · intro j hj
    exact (same j (by rw [Vector.length_toList] at hj; omega)).trans (old.iv j hj)
  · have auth := old.auth
    have limits := fit.2
    cases kind : h.authdata <;> rw [kind,AuthBytes] at auth <;> simp only [AuthBytes]
    · exact same.octets 40 auth (by simp)
    · exact ⟨same.octets 72 auth.1 (by simp),(same.word 88 (by decide)).trans auth.2⟩
    · rename_i id signature ephemeral enr
      rw [kind] at limits
      obtain ⟨sig,key,record⟩ := limits
      exact ⟨same.octets 40 auth.1 (by simp),
        same.octets 96 auth.2.1 (by simp only [Array.length_toList]; change signature.data.size = 64 at sig; omega),
        same.octets 160 auth.2.2.1 (by simp only [Array.length_toList]; change ephemeral.data.size = 33 at key; omega),
        same.buffer 200 324 _ auth.2.2.2 (by omega)⟩
  · have bound := fit.1
    simp only [opening,ByteArray.size,List.size_toArray]
    omega

theorem SameHeader.reset (m : Memory) (p : Word) : SameHeader m (OnDatagram.reset m p) (p+136) := by
  intro j hj
  apply reset_outside
  intro k hk
  simpa only [BitVec.ofNat_add,← BitVec.add_assoc] using
    offsets_ne p (136+j) (5472+k) (by omega) (by omega) (by omega)

end Discv5.OnDatagram
