import ImportedProofs.Discv5MessageDecrypt.X86_64.Guard
import Reference.Discv5MessageDecrypt

namespace Discv5.MessageDecrypt.X86_64

open X86

theorem guard_uses_decoded_sealed_count {packet clear header} (decoded : DecodedPrefix packet clear header)
    (s : Cpu) (live : s.ms = none) (canonicalTarget : canonical (s.rip + 97#64) = true)
    (packetCount : (s.regs.get .r15).toNat = packet.size)
    (headerCount : (s.regs.get .r14).toNat = header.associated.size) :
    (s.regs.get .r15 - s.regs.get .r14).toNat = (sealed packet header).size ∧
    24 + (sealed packet header).size ≤ 1320 ∧
    (executeGuard s).rip =
      if (sealed packet header).size < 17 then s.rip + 97#64 else s.rip + 20#64 := by
  have noBorrow : (s.regs.get .r14).toNat ≤ (s.regs.get .r15).toNat := by
    rw [packetCount, headerCount]
    exact decoded.associated_bounds.2.2
  have count : (s.regs.get .r15).toNat - (s.regs.get .r14).toNat = (sealed packet header).size := by
    rw [packetCount, headerCount, decoded.sealed_size.1]
  have sealedBound := decoded.sealed_size.2
  have fits : (s.regs.get .r15).toNat - (s.regs.get .r14).toNat ≤ 1217 := count.symm ▸ sealedBound
  have actual := execute_admissible_guard s live canonicalTarget noBorrow fits
  rw [count] at actual
  exact ⟨(BitVec.toNat_sub_of_le noBorrow).trans count, by omega, actual⟩

end Discv5.MessageDecrypt.X86_64
