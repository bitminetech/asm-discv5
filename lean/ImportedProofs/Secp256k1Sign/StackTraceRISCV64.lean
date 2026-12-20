import ImportedProofs.Secp256k1Sign.SavedMemoryRISCV64

namespace Discv5.IDSign.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort

private theorem slot_offsets :
    [0,1,2,3,4,5,6,7,8,11,12].map (fun i => BitVec.ofNat 64 (i * 8)) =
      [0, 8, 16, 24, 32, 40, 48, 56, 64, 88, 96] := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem entry_data (s : CPU) :
    Reseed.RISCV64.dataTrace prefixOps s = ([0,1,2,3,4,5,6,7,8,11,12].map (fun i => BitVec.ofNat 64 (i * 8))).map
      (fun offset => .write (frameSP s + offset) .double) := by
  rw [slot_offsets]
  simp (config := {decide := true}) [Reseed.RISCV64.dataTrace, prefixOps, savedRegs, Instruction.step,
    Op.accesses, CPU.advance, CPU.put, CPU.reg, CPU.write, frameSP, BitVec.sub_eq_add_neg]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem exit_data (s : CPU) :
    Reseed.RISCV64.dataTrace exitOps s = ([0,1,2,3,4,5,6,7,8,11,12].map (fun i => BitVec.ofNat 64 (i * 8))).map
      (fun offset => .read (s.reg 2 + offset) .double) := by
  rw [slot_offsets]
  simp (config := {decide := true}) [Reseed.RISCV64.dataTrace, exitOps, savedRegs, Instruction.step,
    Op.accesses, CPU.advance, CPU.put, CPU.reg]

end Discv5.IDSign.RISCV64
