import Proofs.Discv5NodesRecordActionSpace

namespace Discv5.NodesRecord
open Discv5.Baseline
open Discv5.OnAddNode (Reader)

variable {l : Layout} {m n : Reader} {idx : Nat} {r : ENRDecode.CheckedRecord}
  {dec : OnAddNode.Decompress} {ver : OnAddNode.Verify} {d : Descriptor l}

def RowFrame (l : Layout) (m n : Reader) : Prop :=
  ∀ a, DataByte l a → ¬LookupWrite l a → m.byte a = n.byte a

theorem RowFrame.trans {o : Reader} (h : RowFrame l m n) (k : RowFrame l n o) :
    RowFrame l m o := fun a hit away => (h a hit away).trans (k a hit away)

theorem DataSame.row (h : DataSame l m n) : RowFrame l m n :=
  fun a hit _ => h a hit

theorem RowFrame.workspace (h : RowFrame l m n) (v : l.Valid)
    (a : Address) (hit : l.workspace.Contains a) : m.byte a = n.byte a :=
  h a (.inl hit) (fun x => v.stateWorkspace a (lookup_write_inside v x).1 hit)

theorem RowFrame.actions (h : RowFrame l m n) (v : l.Valid)
    (a : Address) (hit : l.actions.Contains a) : m.byte a = n.byte a :=
  h a (.inr (.inr hit)) (fun x => v.stateActions a (lookup_write_inside v x).1 hit)

theorem RowFrame.resident (h : RowFrame l m n) (v : l.Valid)
    (ok : OnAddNode.selected dec ver d.wire = some r) (before : Resident d r n.byte) :
    Resident d r m.byte :=
  before.staged v (OnAddNode.valid_length ok).2 (accepted_key ok) (fun a hit _ => h.workspace v a hit)

theorem RowFrame.peer (h : RowFrame l m n) (v : l.Valid) (before : StagedPeer l n r) :
    StagedPeer l m r :=
  StagedPeer.preserve v before (fun a hit => h.workspace v a ((Layout.view_inside v).2 a hit))

theorem found_state (v : l.Valid) (slot : l.lookupIndex = some idx)
    (a : Address) (hit : l.found.Contains a) : l.stateRegion.Contains a :=
  (lookup_write_inside v ⟨idx,slot,.inl hit⟩).1

theorem candidates_state (v : l.Valid) (slot : l.lookupIndex = some idx)
    (a : Address) (hit : l.candidates.Contains a) : l.stateRegion.Contains a :=
  (lookup_write_inside v ⟨idx,slot,.inr hit⟩).1

theorem InputsSame.lookup (h : InputsSame l m n) (v : l.Valid) (slot : l.lookupIndex = some idx)
    (limit : peerCount n l.lookup ≤ 16) : lookupAt m l.lookup = lookupAt n l.lookup := by
  have whole := Layout.lookup_bounds v slot
  have candidates := (Layout.lookup_writes v slot).2.1
  have eq : m.Same n (l.lookup+48#64) 1800 :=
    same_region candidates.1 (fun a hit => h a (.inr (candidates_state v slot a hit)))
  have same : m.Same n (l.lookup+40#64) 8 :=
    same_region (Layout.lookup_writes v slot).1.1 (fun a hit => h a (.inr (found_state v slot a hit)))
  have head := lookup_head (m := m) (n := n) v slot (fun a hit _ => h a (.inr (whole.1.2 a hit)))
  unfold lookupAt
  rw [head,same.word,peers_preserved eq limit]

end Discv5.NodesRecord
