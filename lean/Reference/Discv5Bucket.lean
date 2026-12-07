import Reference.Discv5LogDistance

namespace Discv5.Bucket

/-- The local node's routing table groups all distances through 240 in bucket zero. -/
def reference (localNode candidate : Discv5.LogDistance.NodeId) : Nat :=
  Discv5.LogDistance.reference localNode candidate - 240

end Discv5.Bucket
