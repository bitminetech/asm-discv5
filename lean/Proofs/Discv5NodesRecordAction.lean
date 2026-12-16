import Proofs.Discv5NodesRecordFind
import Proofs.Discv5NodesRecordSearch

namespace Discv5.NodesRecord

open Discv5.Baseline
open Discv5.OnAddNode (Inside window window_base window_inside)
open Discv5.LogDistance (NodeId)

def actionView (a : EmitFound.Record) :=
  (a.reservation, (List.range 32).map a.nodeId, a.encoding)

def lookupView (row : Lookup) := (row.target, row.found, row.active.map visible)

def Equivalent (x y : Result) : Prop :=
  x.routing = y.routing ∧ x.lookup.map lookupView = y.lookup.map lookupView ∧
    x.action.map actionView = y.action.map actionView

theorem Equivalent.refl (r : Result) : Equivalent r r := ⟨rfl,rfl,rfl⟩

theorem Encodes.action {bytes : Nat → BitVec 8} {id : NodeId} (enc : Encodes bytes id)
    (capacity used : Nat) (e : EthLib.Networking.Enr.Enr) :
    (EmitFound.reference capacity used bytes e).map actionView =
      (EmitFound.reference capacity used (NodeAdd.idBytes id) e).map actionView := by
  have same : (List.range 32).map bytes = (List.range 32).map (NodeAdd.idBytes id) :=
    List.map_congr_left (fun j h => enc j (List.mem_range.mp h))
  cases h : e.encode with
  | error => simp [EmitFound.reference,h]
  | ok wire =>
    rw [EmitFound.reference_encoded _ _ _ h, EmitFound.reference_encoded _ _ _ h]
    cases Action.reference capacity used (EmitFound.length wire.size) EmitFound.kind <;>
      simp [actionView,same]

theorem fresh_result {i : Input} {record : NodeAdd.CheckedRecord} {ep : ENREndpoint.Endpoint}
    {row : Lookup} {gap : Bytes} {actualId : Nat → BitVec 8}
    (someLookup : i.lookup = some row) (width : gap.length = 7)
    (enc : Encodes actualId record.id)
    (unseen : CandidateInsert.alreadyKnown (privateView record ep gap) row.active = false) :
    let updated := CandidateInsert.reference i.table.localId row.target (privateView record ep gap) row.active
    Equivalent
      ⟨NodeAdd.reference i.table record,
       some {row with found := row.found + 1, active := updated.2},
       EmitFound.reference i.capacity i.used actualId record.enr⟩
      (accepted i record ep) := by
  have absent : CandidateInsert.alreadyKnown (candidate record ep) row.active = false := unseen
  rw [fresh someLookup absent]
  refine ⟨rfl,?_,enc.action _ _ _⟩
  simp only [Option.map_some,lookupView,(projected_insert (record := record) (ep := ep)
    width i.table.localId row.target row.active).2]

/-- There is no caller-visible partial action when the reservation fails.
The lookup count and candidate update are independent of the reservation. -/
theorem full_queue {i : Input} {record : NodeAdd.CheckedRecord} {ep : ENREndpoint.Endpoint}
    {row : Lookup} (someLookup : i.lookup = some row)
    (unseen : CandidateInsert.alreadyKnown (candidate record ep) row.active = false)
    {wire : ByteArray} (encoded : record.enr.encode = .ok wire)
    (full : i.capacity - 24 - i.used < EmitFound.length wire.size) :
    (accepted i record ep).action = none ∧
    (accepted i record ep).lookup.map Lookup.found = some (row.found + 1) := by
  rw [fresh someLookup unseen]
  simp only [EmitFound.reference_encoded _ _ _ encoded, Action.reference, Action.bufferHeader,
    if_neg (Nat.not_le.mpr full),Option.map_none,Option.map_some,and_self]

theorem action_grant {l : Layout} {used : Nat} (v : l.Valid)
    (fit : 24 + used ≤ l.actions.size) (aligned : used % 8 = 0)
    {wire : ByteArray} {e : EthLib.Networking.Enr.Enr} (encoded : e.encode = .ok wire)
    (small : wire.size ≤ 300) {id : Nat → BitVec 8} {result : EmitFound.Record}
    (emitted : EmitFound.reference l.actions.size used id e = some result) :
    result.encoding = wire ∧ result.nodeId = id ∧
    result.reservation.offset = 24 + used ∧ result.reservation.kind = 2 ∧
    result.reservation.usedAfter = used + result.reservation.length ∧
    56 + wire.size ≤ result.reservation.length ∧ result.reservation.length ≤ 360 ∧
    result.reservation.length % 8 = 0 ∧
    Inside (window l.actions.base result.reservation.offset result.reservation.length) l.actions ∧
    (window l.actions.base result.reservation.offset result.reservation.length).base.toNat % 8 = 0 := by
  rw [EmitFound.reference_encoded _ _ _ encoded, Action.reference] at emitted
  split at emitted
  · rename_i room
    simp only [Option.map_some,Option.some.injEq] at emitted
    subst result
    simp only [Action.bufferHeader, EmitFound.length, EmitFound.dataOffset] at room ⊢
    have before : 24 + used < l.actions.size := by omega
    refine ⟨trivial,trivial,trivial,rfl,trivial,by omega,by omega,by omega,window_inside v.actionsValid before
      (by omega),?_⟩
    have := v.actionsAligned
    rw [window, window_base v.actionsValid before]
    omega
  · contradiction

end Discv5.NodesRecord
