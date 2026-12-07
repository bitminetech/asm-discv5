import Proofs.Discv5WakeupARM64Contract
import Equal.Discv5ActionARM64

theorem ARM64.discv5_wakeup.equal : Discv5.Baseline.Equal Discv5.Wakeup.ARM64.requirements :=
  Discv5.Wakeup.ARM64.prove ARM64.discv5_action.equal
