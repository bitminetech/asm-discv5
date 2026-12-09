import Models.Discv5IPFitsRISCV64Boundary
import Proofs.Discv5IPLANRISCV64Paths
import Proofs.Discv5IPFitsReference

namespace Discv5.IPFits.RISCV64

open Discv5.Baseline Discv5.RISCV64.LinuxRAM

theorem endpoint_byte (m : LinuxMapping) (p : Address) (i : Nat) (within : i < 16) :
    (endpoint m p).byte i = m.byteAt (p + 16#64 + BitVec.ofNat 64 i) := by
  by_cases low : i < 8
  · have h := Discv5.IPLAN.RISCV64.mapped_octet m (p + 16#64) i low
    simpa [Endpoint.byte, endpoint, Discv5.IPLAN.RISCV64.address, low, Nat.mul_comm] using h
  · have fit : i - 8 < 8 := by omega
    have h := Discv5.IPLAN.RISCV64.mapped_octet m (p + 24#64) (i - 8) fit
    have addr : p + 24#64 + BitVec.ofNat 64 (i - 8) = p + 16#64 + BitVec.ofNat 64 i := by
      have eqn : 8 + (i - 8) = i := by omega
      have bits : BitVec.ofNat 64 i = 8#64 + BitVec.ofNat 64 (i - 8) := by
        calc
          BitVec.ofNat 64 i = BitVec.ofNat 64 (8 + (i - 8)) := congrArg (BitVec.ofNat 64) eqn.symm
          _ = _ := BitVec.ofNat_add 8 (i - 8)
      rw [bits, ← BitVec.add_assoc]
      congr 1
      rw [BitVec.add_assoc]
      rfl
    rw [addr] at h
    simpa [Endpoint.byte, endpoint, Discv5.IPLAN.RISCV64.address, low, Nat.mul_comm] using h

end Discv5.IPFits.RISCV64
