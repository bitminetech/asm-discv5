import Proofs.Discv5NodesRecordInitial

namespace Discv5.NodesRecord
open Discv5.Baseline
open Discv5.OnAddNode (Reader selected)

variable {l : Layout} {d : Descriptor l} {m n o : Reader} {q : Request}
  {dec : OnAddNode.Decompress} {ver : OnAddNode.Verify}
  {r : ENRDecode.CheckedRecord} {idx : Nat} {id : Nat → BitVec 8}

def Outcome (ok : selected dec ver d.wire = some r) (n : Reader) (q : Request)
    (m : Reader) (action : Option EmitFound.Record) : Prop :=
  Equivalent
    ⟨NodeAdd.reference (n.table l.workspace.base) (OnAddNode.routed d.wire r (accepted_key ok)),
      rowAt l m, action⟩
    (reference dec ver (inputAt l n q) l.descriptor)

theorem row_present (m : Reader) (slot : l.lookupIndex = some idx) :
    rowAt l m = some (lookupAt m l.lookup) := by simp [rowAt,slot]

theorem Outcome.absent (ok : selected dec ver d.wire = some r) (h : Forward (inputAt l n q) r)
    (slot : l.lookupIndex = none) : Outcome ok n q m none := by
  have e (a : Reader) : rowAt l a = none := by simp [rowAt,slot]
  unfold Outcome
  rw [Descriptor.no_row ok h (e n),e m]
  exact Equivalent.refl _

theorem Outcome.known (ok : selected dec ver d.wire = some r) (h : Forward (inputAt l n q) r)
    (v : l.Valid) (init : Initial l n q) (slot : l.lookupIndex = some idx)
    (before : Unchanged l m n) (peer : StagedPeer l m r)
    (seen : seenAt l m = true) : Outcome ok n q m none := by
  have eq := before.lookup v init slot
  unfold Outcome
  rw [Descriptor.repeat_peer ok h (row_present n slot) peer (congrArg Lookup.active eq) seen,
    row_present m slot,eq]
  exact Equivalent.refl _

theorem InputsSame.before_lookup (h : InputsSame l m o) (v : l.Valid) (init : Initial l n q)
    (slot : l.lookupIndex = some idx) (before : Unchanged l o n) :
    lookupAt m l.lookup = lookupAt n l.lookup :=
  (h.lookup v slot (before.limit v init slot)).trans (before.lookup v init slot)

theorem RowFrame.staged (h : RowFrame l m n) (v : l.Valid) :
    peerAt m l.view.base = peerAt n l.view.base :=
  peer_preserved (same_region (Layout.view_inside v).1
    (fun a hit => h.workspace v a ((Layout.view_inside v).2 a hit)))

theorem counted_before_insert (v : l.Valid) (init : Initial l n q) (slot : l.lookupIndex = some idx)
    (before : lookupAt m l.lookup = lookupAt n l.lookup)
    {c : Reader} (inc : lookupAt o l.lookup =
      {lookupAt m l.lookup with found := (lookupAt m l.lookup).found + 1#64})
    (prior : DataSame l c o) :
    lookupAt c l.lookup = {lookupAt n l.lookup with found := (lookupAt n l.lookup).found + 1#64} := by
  have count : peerCount o l.lookup ≤ 16 := by
    rw [lookup_count (l := l) (m := o) (n := n) (by rw [inc,before])]
    exact init.limit idx slot
  have data : InputsSame l c o := fun a hit => prior a (hit.elim Or.inl (fun st => .inr (.inl st)))
  rw [data.lookup v slot count,inc,before]

/-- The search sees the original row. Insertion sees the incremented
counter, which is not an input to the ordering of candidates. -/
theorem Outcome.fresh (ok : selected dec ver d.wire = some r) (h : Forward (inputAt l n q) r)
    (v : l.Valid) (init : Initial l n q) (slot : l.lookupIndex = some idx)
    (before : Unchanged l m n) (peer : StagedPeer l m r)
    (unseen : seenAt l m = false) (identity : Encodes id (decodedId r))
    {e k c : Reader} (emitted : InputsSame l e m)
    (countFrame : RowFrame l k e)
    (inc : lookupAt k l.lookup = {lookupAt e l.lookup with found := (lookupAt e l.lookup).found + 1#64})
    (prior : DataSame l c k)
    (insertFrame : RowFrame l o k)
    (update : lookupAt o l.lookup = {lookupAt c l.lookup with
      active := (insertion c l.selfId.base l.lookup l.view.base).2}) :
    Outcome ok n q o (EmitFound.reference l.actions.size (usedAt l n) id r.record) ∧
    RoutingFrame l o n ∧ (∀ a, l.actions.Contains a → o.byte a = e.byte a) := by
  have beforeCount := emitted.before_lookup v init slot before
  have afterCount := counted_before_insert v init slot beforeCount inc prior
  have common := (countFrame.routing v).trans ((emitted.routing v).trans before.routing)
  refine ⟨?_,(insertFrame.routing v).trans common,(insertFrame.trans countFrame).actions v⟩
  have self := (before.routing.table v init).2
  have selfC := (((prior.row.routing v).trans common).table v init).2
  have head : c.node l.lookup = (lookupAt n l.lookup).target := congrArg Lookup.target afterCount
  have active : peers c l.lookup = (lookupAt n l.lookup).active := congrArg Lookup.active afterCount
  have first := before.lookup v init slot
  have peerEq : peerAt c l.view.base = peerAt m l.view.base := by
    have viewBytes : e.Same m l.view.base 104 := same_region (Layout.view_inside v).1
      (fun a hit => emitted a (.inl ((Layout.view_inside v).2 a hit)))
    exact ((prior.row.trans countFrame).staged v).trans (peer_preserved viewBytes)
  have agree : insertion c l.selfId.base l.lookup l.view.base =
      insertion m l.selfId.base l.lookup l.view.base := by
    have key : m.node l.lookup = (lookupAt n l.lookup).target := congrArg Lookup.target first
    have list : peers m l.lookup = (lookupAt n l.lookup).active := congrArg Lookup.active first
    unfold insertion
    rw [selfC,self,head,key,peerEq,active,list]
  unfold Outcome
  rw [row_present o slot,update,agree,afterCount]
  exact Descriptor.new_peer ok h (row_present n slot) peer first self unseen identity

end Discv5.NodesRecord
