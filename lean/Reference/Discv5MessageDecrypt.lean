import EthLib.Base.Bytes
import EthLib.Networking.Discv5.Message
import Init.Data.ByteArray.Lemmas

namespace Discv5.MessageDecrypt

/-- The portions of a decoded packet that the opening operation consumes. -/
structure Header where
  associated : ByteArray
  nonce : Vector UInt8 12

/-- The protocol decoder's checks on the clear prefix. The clear prefix includes the
masking IV. Its correspondence to the received bytes is supplied by the unmasking
adapter. This relation needs no validation of the sealed suffix. -/
structure DecodedPrefix (packet clear : ByteArray) (header : Header) : Prop where
  packetMin : 63 ≤ packet.size
  packetMax : packet.size ≤ 1280
  staticHeader : 39 ≤ clear.size
  protocol : clear.extract 16 22 = ⟨#[100, 105, 115, 99, 118, 53]⟩
  version : clear[22]! ≠ 0 ∨ clear[23]! ≠ 0
  fits : 39 + (256 * clear[37]!.toNat + clear[38]!.toNat) ≤ packet.size
  authLimit : 256 * clear[37]!.toNat + clear[38]!.toNat ≤ 473
  authFitsClear : 39 + (256 * clear[37]!.toNat + clear[38]!.toNat) ≤ clear.size
  flags :
    (clear[24]! = 0 ∧ 256 * clear[37]!.toNat + clear[38]!.toNat = 32 ∧ 87 ≤ packet.size) ∨
    (clear[24]! = 1 ∧ 256 * clear[37]!.toNat + clear[38]!.toNat = 24) ∨
    (clear[24]! = 2 ∧ 131 ≤ 256 * clear[37]!.toNat + clear[38]!.toNat ∧
      256 * clear[37]!.toNat + clear[38]!.toNat ≤ 431 ∧ clear[71]! = 64 ∧ clear[72]! = 33)
  associated : header.associated = clear.extract 0
    (39 + (256 * clear[37]!.toNat + clear[38]!.toNat))
  nonce : header.nonce = EthLib.Base.readBytes clear 25 12 (by omega)

def sealed (packet : ByteArray) (header : Header) : ByteArray :=
  packet.extract header.associated.size packet.size

theorem DecodedPrefix.associated_size {packet clear header} (decoded : DecodedPrefix packet clear header) :
    header.associated.size = 39 + (256 * clear[37]!.toNat + clear[38]!.toNat) := by
  rw [decoded.associated, ByteArray.size_extract, Nat.min_eq_left decoded.authFitsClear, Nat.sub_zero]

theorem DecodedPrefix.associated_bounds {packet clear header} (decoded : DecodedPrefix packet clear header) :
    63 ≤ header.associated.size ∧ header.associated.size ≤ 512 ∧ header.associated.size ≤ packet.size := by
  rw [decoded.associated_size]
  refine ⟨?_, by have := decoded.authLimit; omega, decoded.fits⟩
  rcases decoded.flags with flag | flag | flag
  · rw [flag.2.1]
    decide
  · rw [flag.2]
    decide
  · have := flag.2.1
    omega

theorem DecodedPrefix.sealed_size {packet clear header} (decoded : DecodedPrefix packet clear header) :
    (sealed packet header).size = packet.size - header.associated.size ∧
      (sealed packet header).size ≤ 1217 := by
  have ⟨minimum, _, fits⟩ := decoded.associated_bounds
  have maximum := decoded.packetMax
  have size : (sealed packet header).size = packet.size - header.associated.size := by
    simp only [sealed, ByteArray.size_extract, Nat.min_self]
  exact ⟨size, by rw [size]; omega⟩

theorem DecodedPrefix.long_unreachable {packet clear header} (decoded : DecodedPrefix packet clear header) :
    ¬1304 < (sealed packet header).size := by
  have := decoded.sealed_size.2
  omega

/-- Opening returns the authenticated byte string. Interpretation of a typed message
uses the pinned EthLib codec on those bytes. -/
def decodePlaintext (plaintext : ByteArray) :
    Except EthLib.Networking.Discv5.MessageError EthLib.Networking.Discv5.Message :=
  EthLib.Networking.Discv5.Message.decode plaintext

end Discv5.MessageDecrypt
