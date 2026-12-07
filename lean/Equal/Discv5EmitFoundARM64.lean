import Proofs.Discv5EmitFoundARM64Contract
import Equal.Discv5ActionARM64
import Equal.Discv5CopyARM64

theorem ARM64.discv5_emit_found.equal : Discv5.Baseline.Equal Discv5.EmitFound.ARM64.requirements :=
  Discv5.EmitFound.ARM64.prove ARM64.discv5_action.equal ARM64.discv5_copy.equal
