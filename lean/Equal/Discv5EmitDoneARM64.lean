import Proofs.Discv5EmitDoneARM64Contract
import Equal.Discv5ActionARM64
import Equal.Discv5CopyARM64

theorem ARM64.discv5_emit_done.equal : Discv5.Baseline.Equal Discv5.EmitDone.ARM64.requirements :=
  Discv5.EmitDone.ARM64.prove ARM64.discv5_action.equal ARM64.discv5_copy.equal
