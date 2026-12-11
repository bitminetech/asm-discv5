import ImportedProofs.Discv5MessageDecrypt.ARM64.Guard
import Reference.Discv5MessageDecrypt

namespace Discv5.MessageDecrypt.ARM64

open Arm64

theorem guard_uses_decoded_sealed_count {packet clear header} (decoded : DecodedPrefix packet clear header)
    (s : State)
    (packetCount : (s.readReg64 .x24).toNat = packet.size)
    (headerCount : (s.readReg64 .x23).toNat = header.associated.size) :
    (sealedCount s).toNat = (sealed packet header).size ∧
    24 + (sealedCount s).toNat ≤ 1312 ∧
    (executeGuard s).pc =
      if (sealed packet header).size < 17 then s.pc + 108#64 else s.pc + 28#64 := by
  have notUnderflow : (s.readReg64 .x23).toNat ≤ (s.readReg64 .x24).toNat := by
    rw [packetCount, headerCount]
    exact decoded.associated_bounds.2.2
  have count : (sealedCount s).toNat = (sealed packet header).size := by
    rw [sealedCount, BitVec.toNat_sub_of_le notUnderflow, packetCount, headerCount, decoded.sealed_size.1]
  have guard := (executeGuard_result s).1
  have bound := decoded.sealed_size.2
  have notShort : ¬(s.readReg64 .x24).toNat < (s.readReg64 .x23).toNat := Nat.not_lt_of_ge notUnderflow
  rw [count] at guard
  have fit := decoded.long_unreachable
  simp only [notShort, fit, or_false, false_or] at guard
  exact ⟨count, by rw [count]; omega, guard⟩

end Discv5.MessageDecrypt.ARM64
