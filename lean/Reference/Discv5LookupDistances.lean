import Reference.Discv5LogDistance
import EthLib.Networking.Discv5.Message

namespace Discv5.LookupDistances

/-- The exact target distance is tried first, including zero for equal IDs.
The two other requests prefer the nearer offset and the higher distance on a tie. -/
def distances (d : Nat) : List Nat :=
  d :: (([d + 1, d - 1, d + 2, d - 2].filter
    fun n => 1 ≤ n && n ≤ EthLib.Networking.Discv5.MAX_DISTANCE).take 2)

/-- The first distance occupies the low 16 bits of the returned word. -/
def pack (xs : List Nat) : BitVec 64 :=
  xs.foldr (fun d packed => BitVec.ofNat 64 d ||| (packed <<< 16)) 0

def reference (target id : Discv5.LogDistance.NodeId) : BitVec 64 × BitVec 64 :=
  let selected := distances (Discv5.LogDistance.reference target id)
  (pack selected, BitVec.ofNat 64 selected.length)

end Discv5.LookupDistances
