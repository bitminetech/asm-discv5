import Proofs.Discv5EmitFoundRISCV64Contract
import Equal.Discv5ActionRISCV64
import Equal.Discv5CopyRISCV64

theorem RISCV64.discv5_emit_found.equal : Discv5.Baseline.Equal Discv5.EmitFound.RISCV64.requirements :=
  Discv5.EmitFound.RISCV64.equal_core RISCV64.discv5_action.equal RISCV64.discv5_copy.equal
