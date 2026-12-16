import Proofs.Discv5NodesRecordRISCV64DistanceLoan
import Proofs.Discv5NodesRecordRISCV64Requested

namespace Discv5.NodesRecord.RISCV64
open LeanRV64D
open Discv5.LogDistance.RISCV64 (Machine EnvironmentSame)

theorem distance_platform {s t : Machine} (kept : EnvironmentSame s t) :
    scanFrame t = scanFrame s := by
  unfold scanFrame spare
  rw [kept.protectedRegisters .x2 rfl,kept.protectedRegisters .x18 rfl,
    kept.protectedRegisters .x19 rfl,kept.protectedRegisters .x26 rfl,
    kept.protectedRegisters .x8 rfl,kept.protectedRegisters .x9 rfl,kept.protectedRegisters .x21 rfl,kept.protectedRegisters .x22 rfl,kept.protectedRegisters .x23 rfl,kept.protectedRegisters .x24 rfl,kept.protectedRegisters .x25 rfl,kept.protectedRegisters .x27 rfl,
    kept.protectedRegisters .x13 rfl,kept.protectedRegisters .x14 rfl]

end Discv5.NodesRecord.RISCV64
