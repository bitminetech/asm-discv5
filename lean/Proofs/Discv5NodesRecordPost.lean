import Proofs.Discv5NodesRecordOutcome

namespace Discv5.NodesRecord
open Discv5.Baseline
open Discv5.OnAddNode (Reader selected window window_base window_inside)

variable {l : Layout} {d : Descriptor l} {m n o : Reader} {q : Request}
  {dec : OnAddNode.Decompress} {ver : OnAddNode.Verify}
  {r : ENRDecode.CheckedRecord} {idx : Nat} {act : Option EmitFound.Record}
  {ok : selected dec ver d.wire = some r}

def Bounded (row : Option Lookup) : Prop :=
  ∀ x, row = some x → x.active.length ≤ 16

theorem Initial.bounded (init : Initial l n q) : Bounded (rowAt l n) := by
  intro x hx
  cases slot : l.lookupIndex with
  | none => simp [rowAt,slot] at hx
  | some idx =>
    rw [row_present n slot] at hx
    cases Option.some.inj hx
    exact Nat.le_trans (Nat.le_of_eq (peers_length n l.lookup)) (init.limit idx slot)

theorem accepted_bounded {i : Input} (limit : Bounded i.lookup) (record : NodeAdd.CheckedRecord)
    (ep : ENREndpoint.Endpoint) : Bounded (accepted i record ep).lookup := by
  cases h : i.lookup with
  | none => rw [no_lookup h]; exact fun _ hx => by contradiction
  | some row =>
    have fit := limit row h
    simp only [accepted,h]
    split
    · intro x hx
      cases Option.some.inj hx
      exact fit
    · intro x hx
      cases Option.some.inj hx
      simp only [CandidateInsert.reference]
      split
      · exact fit
      · exact (List.length_take_le _ _)

theorem Outcome.limit (h : Outcome ok n q m act) (init : Initial l n q)
    (forward : Forward (inputAt l n q) r) (slot : l.lookupIndex = some idx) :
    peerCount m l.lookup ≤ 16 := by
  have rows : (rowAt l m).map lookupView =
      (reference dec ver (inputAt l n q) l.descriptor).lookup.map lookupView := h.2.1
  rw [Descriptor.routed ok forward,row_present m slot] at rows
  have upper := accepted_bounded (i := inputAt l n q) init.bounded
    (OnAddNode.routed d.wire r (accepted_key ok)) (endpointOf r).2
  cases output : (accepted (inputAt l n q)
      (OnAddNode.routed d.wire r (accepted_key ok)) (endpointOf r).2).lookup with
  | none => rw [output] at rows; contradiction
  | some x =>
    rw [output] at rows
    have agree := congrArg (fun t => t.2.2.length) (Option.some.inj rows)
    simp only [lookupView,lookupAt,List.length_map,peers_length] at agree
    exact Nat.le_trans (Nat.le_of_eq agree) (upper x output)

def QueueSame (l : Layout) (m n : Reader) := ∀ a, l.actions.Contains a → m.byte a = n.byte a

def RowSame (l : Layout) (m n : Reader) :=
  ∀ i, l.lookupIndex = some i → ∀ a, (l.lookupSlot i).Contains a → m.byte a = n.byte a

theorem DataSame.rows (h : DataSame l m n) (v : l.Valid) : RowSame l m n :=
  fun _ slot a hit => h a (.inr (.inl ((Layout.lookup_bounds v slot).1.2 a hit)))

theorem RowSame.trans (h : RowSame l m n) (k : RowSame l n o) : RowSame l m o :=
  fun i slot a hit => (h i slot a hit).trans (k i slot a hit)

theorem QueueSame.trans (h : QueueSame l m n) (k : QueueSame l n o) : QueueSame l m o :=
  fun a hit => (h a hit).trans (k a hit)

theorem Outcome.transfer (h : Outcome ok n q m act) (v : l.Valid) (init : Initial l n q)
    (forward : Forward (inputAt l n q) r) (same : RowSame l o m) :
    Outcome ok n q o act := by
  have eq : rowAt l o = rowAt l m := by
    cases slot : l.lookupIndex with
    | none => simp [rowAt,slot]
    | some i =>
      rw [row_present o slot,row_present m slot,same_lookup v slot (same i slot) (h.limit init forward slot)]
  unfold Outcome
  rw [eq]
  exact h

def VisibleByte (l : Layout) (a : Address) :=
  l.actions.Contains a ∨ ∃ i, l.lookupIndex = some i ∧ (l.lookupSlot i).Contains a

theorem VisibleByte.frame (v : l.Valid) {a : Address} (hit : VisibleByte l a)
    (wire : ByteArray) (code : Region) :
    let layout := l.routing wire code
    ¬layout.nodeStack.Contains a ∧ ¬layout.table.Contains a ∧ ¬layout.timer.Contains a := by
  intro layout
  have timer : OnAddNode.Inside layout.timer l.header :=
    window_inside (show l.header.Valid from by
      have sub := window_inside v.stateValid (off := 0) (n := 2096)
        (by change 0 < 245392; decide) (by change 0 + 2096 ≤ 245392; decide)
      simpa [Layout.stateRegion,OnAddNode.window,Layout.header] using sub.1)
        (by change 168 < 2096; decide) (by change 168 + 8 ≤ 2096; decide)
  have stack : layout.nodeStack = OnAddNode.belowSP l.childSP l.target.nodeBytes := by
    dsimp only [layout,OnAddNode.Layout.nodeStack]
    rw [Layout.routing_child]
    rfl
  rw [stack]
  have rest : ¬l.childStack.Contains a := by
    apply DataByte.child _ v
    rcases hit with h|⟨_,slot,h⟩
    · exact .inr (.inr h)
    · exact .inr (.inl ((Layout.lookup_bounds v slot).1.2 a h))
  refine ⟨fun h => rest ((Layout.stack_partition v).2.2.2.1.2 a h),?_⟩
  rcases hit with h|⟨_,slot,h⟩
  · have tab : OnAddNode.Inside l.table l.stateRegion := window_inside v.stateValid
      (by change 2096 < 245392; decide) (by change 2096 + 442*448 ≤ 245392; decide)
    have tm : OnAddNode.Inside layout.timer l.stateRegion := window_inside v.stateValid
      (by change 168 < 245392; decide) (by change 168 + 8 ≤ 245392; decide)
    exact ⟨fun k => v.stateActions a (tab.2 a k) h,fun k => v.stateActions a (tm.2 a k) h⟩
  · obtain ⟨_,table,head⟩ := Layout.lookup_separate v slot
    exact ⟨fun k => table a k h,fun k => head a (timer.2 a k) h⟩

end Discv5.NodesRecord
