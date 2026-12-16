import Proofs.Discv5NodesRecordSearch

namespace Discv5.NodesRecord
open Discv5.Baseline

theorem Scan.empty_misses {m : OnAddNode.Bytes} {word count ptr : Address}
    {reads : List Address} {found : Bool} (h : Scan m word count ptr reads found) :
    (reads.isEmpty && found) = false := by
  cases h <;> rfl

end Discv5.NodesRecord
