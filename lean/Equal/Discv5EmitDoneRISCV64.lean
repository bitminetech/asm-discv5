import Proofs.Discv5EmitDoneRISCV64Contract
import Equal.Discv5ActionRISCV64
import Equal.Discv5CopyRISCV64

theorem RISCV64.discv5_emit_done.equal : Discv5.Baseline.Equal Discv5.EmitDone.RISCV64.requirements :=
  Discv5.EmitDone.RISCV64.equal_core RISCV64.discv5_action.equal RISCV64.discv5_copy.equal
