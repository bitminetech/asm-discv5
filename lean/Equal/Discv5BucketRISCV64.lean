import Requirements.Discv5BucketRISCV64
import Proofs.Discv5BucketRISCV64Contract
import Equal.Discv5LogDistanceRISCV64

theorem RISCV64.discv5_bucket.equal : Discv5.Baseline.Equal Discv5.Bucket.RISCV64.requirements :=
  Discv5.Bucket.RISCV64.prove RISCV64.discv5_log_distance.equal
