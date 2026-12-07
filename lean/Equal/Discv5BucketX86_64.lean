import Requirements.Discv5BucketX86_64
import Proofs.Discv5BucketX86_64Contract
import Equal.Discv5LogDistanceX86_64

theorem X86_64.discv5_bucket.equal : Discv5.Bucket.X86_64.EqualStatement :=
  Discv5.Bucket.X86_64.verified X86_64.discv5_log_distance.equal
