import Proofs.HKDFSHA256.Reference

namespace Discv5.Imported.HKDFExtract

open Crypto.Reference EthLib.Cryptography.Hash

/-- Extract output in increasing byte-address order, as the assembly exposes it. -/
def packedOutput (output : Vector (BitVec 8) 32) : ByteArray :=
  EthLib.Base.packBytes (output.map UInt8.ofBitVec)

theorem packedOutput_hmac (salt ikm : ByteList) :
    packedOutput ((Hmac.hmac32 salt.bytes ikm.bytes).map UInt8.toBitVec) =
      Hkdf.extract salt.bytes ikm.bytes := by
  rw [← hkdfExtract_ethlib]
  unfold packedOutput
  congr 1
  apply Vector.ext
  intro i hi
  simp

theorem status_success (salt ikm : ByteList) (capacity : Nat)
    (room : hmacScratchRequired ikm ≤ capacity) :
    (hkdfExtract salt ikm capacity).status = 0 := by
  rw [hkdfExtract_success _ _ _ room]
  rfl

theorem status_short (salt ikm : ByteList) (capacity : Nat)
    (short : capacity < hmacScratchRequired ikm) :
    (hkdfExtract salt ikm capacity).status = 1 := by
  rw [hkdfExtract_insufficient _ _ _ short]
  rfl

/-- The challenge descriptor reserves one unused byte after the wire challenge. -/
def challengeList (challenge : ByteArray) : ByteList := ⟨88, 24, challenge⟩

/-- The shared-point descriptor reserves 40 bytes for its 33-byte encoding. -/
def sharedPointList (sharedPoint : ByteArray) : ByteList := ⟨64, 24, sharedPoint⟩

theorem challenge_layout (challenge : ByteArray) (length : challenge.size = 63) :
    (challengeList challenge).WellFormed := by
  simp [challengeList, ByteList.WellFormed, length]

theorem shared_point_layout (sharedPoint : ByteArray) (length : sharedPoint.size = 33) :
    (sharedPointList sharedPoint).WellFormed := by
  simp [sharedPointList, ByteList.WellFormed, length]

theorem derive_keys_scratch_room (sharedPoint : ByteArray) (length : sharedPoint.size = 33) :
    hmacScratchRequired (sharedPointList sharedPoint) ≤ 136 := by
  simp [hmacScratchRequired, sharedPointList, length]

end Discv5.Imported.HKDFExtract
