import Reference.Discv5LogDistance

namespace Discv5.LookupDistances

/-- The exact target distance is tried first, including zero for equal IDs.
The two other requests prefer the nearer offset and the higher distance on a tie. -/
def distances (d : Nat) : List Nat :=
  d :: (([d + 1, d - 1, d + 2, d - 2].filter fun n => 1 ≤ n && n ≤ 256).take 2)

/-- The first distance occupies the low 16 bits of the returned word. -/
def pack (xs : List Nat) : BitVec 64 :=
  xs.foldr (fun d packed => BitVec.ofNat 64 d ||| (packed <<< 16)) 0

def reference (target id : Discv5.LogDistance.NodeId) : BitVec 64 × BitVec 64 :=
  let selected := distances (Discv5.LogDistance.reference target id)
  (pack selected, BitVec.ofNat 64 selected.length)

private theorem bitLengthUpTo_le {width : Nat} (value : BitVec width) (bound : Nat) :
    Discv5.LogDistance.bitLengthUpTo value bound ≤ bound := by
  induction bound with
  | zero => exact Nat.le_refl 0
  | succ n prev =>
    simp only [Discv5.LogDistance.bitLengthUpTo]
    split <;> omega

theorem logDistance_le (target id : Discv5.LogDistance.NodeId) :
    Discv5.LogDistance.reference target id ≤ 256 :=
  bitLengthUpTo_le (target ^^^ id) 256

end Discv5.LookupDistances
