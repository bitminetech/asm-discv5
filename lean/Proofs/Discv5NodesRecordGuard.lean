import Proofs.Discv5NodesRecordStack
import Proofs.Discv5NodesRecordWorkspace
import Proofs.Discv5NodesRecordPrefix

namespace Discv5.NodesRecord.Layout
open Discv5.Baseline
open Discv5.OnAddNode (window_base)

def tag (l : Layout) : Address :=
  match l.descriptor with
  | .bytes _ => 1
  | .list _ => 2

theorem tag_byte {l : Layout} (v : l.Valid) {i : Nat} (hi : i < 8) :
    l.item.Contains (l.item.base + BitVec.ofNat 64 i) := by
  have inside : i < l.item.size := by change i < 32; omega
  rw [Region.Contains,window_base (item_inside v).1 inside]
  omega

theorem tag_workspace {l : Layout} (v : l.Valid) {i : Nat} (hi : i < 8) :
    l.workspace.Contains (l.item.base + BitVec.ofNat 64 i) :=
  (items_inside v).2 _ ((item_inside v).2 _ (tag_byte v hi))

theorem bytes_case {l : Layout} (b : ByteArray) (isBytes : l.descriptor = .bytes b) :
    l.tag ≠ 2#64 ∧ ∀ d v i, reference d v i l.descriptor = ignored i := by
  rw [tag,isBytes]
  exact ⟨by change 1#64 ≠ 2#64; decide,fun d v i => skip_bytes d v i b⟩

end Discv5.NodesRecord.Layout
