import Proofs.Discv5NodesRecordBorrow

namespace Discv5.NodesRecord
open Discv5.Baseline
open Discv5.OnAddNode (window window_inside Inside Reader)

variable {l : Layout} {m n : Reader} {r : ENRDecode.CheckedRecord} {d : Descriptor l}
  {dec : OnAddNode.Decompress} {ver : OnAddNode.Verify}

theorem count_space (v : l.Valid) : Inside (window l.actions.base 16 8) l.actions :=
  window_inside v.actionsValid (by have := v.actionsRoom; omega) v.actionsRoom

theorem action_space {used : Nat} {id : Nat → BitVec 8} {wire : ByteArray}
    {record : EmitFound.Record} (v : l.Valid)
    (encoded : r.record.encode = .ok wire)
    (emitted : EmitFound.reference l.actions.size used id r.record = some record) :
    Inside (window l.actions.base (Action.bufferHeader + used) (EmitFound.length wire.size)) l.actions := by
  rw [EmitFound.reference_encoded _ _ _ encoded,Action.reference] at emitted
  have positive : 0 < EmitFound.length wire.size := by
    unfold EmitFound.length EmitFound.dataOffset
    omega
  split at emitted
  · exact window_inside v.actionsValid (by omega) (by omega)
  · contradiction

def InputsSame (l : Layout) (m n : Reader) : Prop :=
  ∀ a, l.workspace.Contains a ∨ l.stateRegion.Contains a → m.byte a = n.byte a

theorem InputsSame.before (h : InputsSame l m n) {o : Reader} (prior : DataSame l n o) :
    InputsSame l m o := fun a hit =>
  (h a hit).trans (prior a (hit.elim Or.inl (fun k => .inr (.inl k))))

theorem InputsSame.resident (h : InputsSame l m n) (v : l.Valid)
    (ok : OnAddNode.selected dec ver d.wire = some r) (before : Resident d r n.byte) :
    Resident d r m.byte :=
  before.staged v (OnAddNode.valid_length ok).2 (accepted_key ok) (fun a hit _ => h a (.inl hit))

theorem InputsSame.peer (h : InputsSame l m n) (v : l.Valid) (before : StagedPeer l n r) :
    StagedPeer l m r :=
  StagedPeer.preserve v before (fun a hit => h a (.inl ((Layout.view_inside v).2 a hit)))

theorem input_separate {a : Address} (v : l.Valid)
    (hit : l.workspace.Contains a ∨ l.stateRegion.Contains a) :
    ¬l.childStack.Contains a ∧ ¬l.actions.Contains a :=
  ⟨DataByte.child (hit.elim Or.inl (fun k => .inr (.inl k))) v,
   hit.elim (v.workspaceActions a) (v.stateActions a)⟩

end Discv5.NodesRecord
