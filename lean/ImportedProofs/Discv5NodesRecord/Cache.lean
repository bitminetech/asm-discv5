import ImportedProofs.Discv5ENRDecode.CanonicalRecord
import Proofs.Discv5NodesRecordAction

namespace Discv5.NodesRecord

open Discv5.Baseline
open Discv5.OnAddNode (Octets Decompress Verify RecordAt Published selected routed word64)
open Discv5.ENRDecode (CheckedRecord decodedRecordEncoding)

variable {d : Decompress} {v : Verify} {wire : ByteArray} {r : CheckedRecord}
    {cache output : Octets}

/-- EmitFound reads the cached length and byte offset from the wrapper's
private ByteList. It gets the 32-byte ID from the authenticated ENR output. -/
structure EmitInput (cache output : Octets) (record : NodeAdd.CheckedRecord) (wire : ByteArray) : Prop where
  encoded : record.enr.encode = .ok wire
  offset : word64 cache 8 = 24#64
  length : (word64 cache 16).toNat = wire.size
  small : wire.size ≤ 300
  extent : (word64 cache 8).toNat + (word64 cache 16).toNat ≤ 328
  payload : ∀ j < wire.size, cache ((word64 cache 8).toNat + j) = wire[j]!.toBitVec
  identity : Encodes output record.id

theorem emit_input (ok : selected d v wire = some r)
    (copied : RecordAt cache wire) (decoded : Published output r) :
    EmitInput cache output (routed wire r (accepted_key ok)) wire := by
  obtain ⟨small,parsed,_⟩ := OnAddNode.selection.mp ok
  have count : (word64 cache 16).toNat = wire.size := by
    rw [copied.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨decodedRecordEncoding parsed,copied.offset,count,small,?_,?_,decoded.id_byte⟩
  · rw [copied.offset,count]
    change 24 + wire.size ≤ 328
    omega
  · intro j hj
    rw [copied.offset]
    have byte := copied.payload.atArray hj
    rw [getElem!_pos wire j hj]
    rw [getElem!_pos wire.data j hj] at byte
    exact byte

theorem emitted_record {l : Layout} (valid : l.Valid)
    (ok : selected d v wire = some r)
    (copied : RecordAt cache wire) (decoded : Published output r)
    {used : Nat} (fit : 24 + used ≤ l.actions.size) (aligned : used % 8 = 0)
    {result : EmitFound.Record}
    (emitted : EmitFound.reference l.actions.size used output r.record = some result) :
    result.encoding = wire ∧ Encodes result.nodeId (routed wire r (accepted_key ok)).id ∧
    result.reservation.kind = 2 ∧ result.reservation.offset = 24 + used ∧
    result.reservation.usedAfter = used + result.reservation.length ∧
    56 + wire.size ≤ result.reservation.length ∧ result.reservation.length ≤ 360 ∧
    result.reservation.length % 8 = 0 ∧
    OnAddNode.Inside (OnAddNode.window l.actions.base result.reservation.offset result.reservation.length)
      l.actions := by
  have input := emit_input ok copied decoded
  obtain ⟨bytes,id,start,kind,next,lo,hi,align,grant,_⟩ :=
    action_grant valid fit aligned input.encoded input.small emitted
  rw [id]
  exact ⟨bytes,input.identity,kind,start,next,lo,hi,align,grant⟩

theorem accepted_unseen {i : Input} {row : Lookup} {gap : Bytes}
    (ok : selected d v wire = some r) (decoded : Published output r)
    (width : gap.length = 7) (someLookup : i.lookup = some row)
    (unseen : CandidateInsert.alreadyKnown (privateView (routed wire r (accepted_key ok))
      (ENREndpoint.reference (OnAddNode.readFields output)).2 gap) row.active = false) :
    let record := routed wire r (accepted_key ok)
    let ep := (ENREndpoint.reference (OnAddNode.readFields output)).2
    let updated := CandidateInsert.reference i.table.localId row.target (privateView record ep gap) row.active
    Equivalent ⟨NodeAdd.reference i.table record,
        some {row with found := row.found + 1, active := updated.2},
        EmitFound.reference i.capacity i.used output r.record⟩
      (accepted i record (ENREndpoint.reference (OnAddNode.fields r)).2) := by
  rw [decoded.fields_eq] at unseen ⊢
  exact fresh_result someLookup width decoded.id_byte unseen

end Discv5.NodesRecord
