import Proofs.Discv5LookupDistancesRISCV64Contract
import Equal.Discv5LogDistanceRISCV64

theorem RISCV64.discv5_lookup_distances.equal : Discv5.Baseline.Equal Discv5.LookupDistances.RISCV64.requirements :=
  Discv5.LookupDistances.RISCV64.prove RISCV64.discv5_log_distance.equal
