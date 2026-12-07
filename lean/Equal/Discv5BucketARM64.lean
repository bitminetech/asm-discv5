import Requirements.Discv5BucketARM64
import Proofs.Discv5BucketARM64Contract
import Equal.Discv5LogDistanceARM64

theorem ARM64.discv5_bucket.equal : Discv5.Bucket.ARM64.EqualStatement :=
  Discv5.Bucket.ARM64.verified ARM64.discv5_log_distance.equal
