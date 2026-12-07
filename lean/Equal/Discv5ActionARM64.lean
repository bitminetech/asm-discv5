import Proofs.Discv5ActionARM64Contract
import Equal.Discv5ZeroARM64

theorem ARM64.discv5_action.equal : Discv5.Baseline.Equal Discv5.Action.ARM64.requirements :=
  Discv5.Action.ARM64.prove ARM64.discv5_zero.equal
