import Proofs.Discv5NodesRecordCounter
import Proofs.Discv5NodesRecordPayload

namespace Discv5.NodesRecord

open Discv5.Baseline
open Discv5.OnAddNode (Decompress Verify Reader selected fields routed)
open Discv5.CandidateInsert (alreadyKnown)

variable {l : Layout} {d : Descriptor l} {dec : Decompress} {ver : Verify}
  {r : ENRDecode.CheckedRecord} {i : Input}

def endpointOf (r : ENRDecode.CheckedRecord) := ENREndpoint.reference (fields r)

/-- Each constructor identifies a branch that bypasses routing.
The decoder's status check precedes all four of these tests. -/
inductive Bypass (i : Input) (r : ENRDecode.CheckedRecord) : Prop where
  | endpoint (missing : (endpointOf r).1 = 0)
  | port (low : (endpointOf r).2.port.toNat ≤ 1024)
  | distance (miss : requested i.request (decodedId r) = false)
  | self (same : decodedId r = i.table.localId)

structure Forward (i : Input) (r : ENRDecode.CheckedRecord) : Prop where
  endpoint : (endpointOf r).1 ≠ 0
  port : 1024 < (endpointOf r).2.port.toNat
  distance : requested i.request (decodedId r) = true
  self : decodedId r ≠ i.table.localId

theorem Bypass.reject (h : Bypass i r) :
    admitted i (decodedId r) (endpointOf r) = false := by
  cases h with
  | endpoint missing => simp [admitted,missing]
  | port low => simp [admitted,Nat.not_lt.mpr low]
  | distance miss => simp [admitted,miss]
  | self same => simp [admitted,same]

theorem Forward.admit (h : Forward i r) :
    admitted i (decodedId r) (endpointOf r) = true := by
  simp [admitted,h.port,h.distance,h.self]
  exact h.endpoint

theorem Descriptor.decision (ok : selected dec ver d.wire = some r) :
    let record := routed d.wire r (accepted_key ok)
    reference dec ver i l.descriptor =
      if admitted i (decodedId r) (endpointOf r) then accepted i record (endpointOf r).2 else ignored i := by
  rw [d.descriptor]
  exact checked_list d.view ok

theorem Descriptor.rejected (bad : selected dec ver d.wire = none) :
    reference dec ver i l.descriptor = ignored i := by
  rw [d.descriptor]
  exact skip_rejected _ _ _ d.view bad

theorem Descriptor.bypassed (ok : selected dec ver d.wire = some r) (h : Bypass i r) :
    reference dec ver i l.descriptor = ignored i := by
  rw [Descriptor.decision ok,h.reject]
  rfl

theorem Descriptor.routed (ok : selected dec ver d.wire = some r) (h : Forward i r) :
    reference dec ver i l.descriptor = accepted i (OnAddNode.routed d.wire r (accepted_key ok))
      (endpointOf r).2 := by
  rw [Descriptor.decision ok,h.admit]
  rfl

/-- Observations at the candidate search boundary. The key and identifier
are copied separately and the padding is recovered from the actual view. -/
structure StagedPeer (l : Layout) (m : Reader) (r : ENRDecode.CheckedRecord) : Prop where
  id : Encodes (octets m l.view.base) (decodedId r)
  key : OnAddNode.observeBytes m.byte (l.view.base+32#64) 33 =
    r.publicKey.data.toList.map UInt8.toBitVec
  endpoint : m.endpoint l.endpointBuffer.base = (endpointOf r).2

variable {m : Reader} {row : Lookup}

theorem StagedPeer.read (h : StagedPeer l m r) (wire : ByteArray) (size : r.publicKey.size = 33) :
    peerAt m l.view.base =
      privateView (routed wire r size) (endpointOf r).2 (padding l m) := by
  rw [staged_view m wire size h.id h.key,h.endpoint]

theorem Descriptor.no_row (ok : selected dec ver d.wire = some r) (h : Forward i r)
    (absent : i.lookup = none) :
    reference dec ver i l.descriptor =
      ⟨NodeAdd.reference i.table (OnAddNode.routed d.wire r (accepted_key ok)),none,none⟩ := by
  rw [Descriptor.routed ok h,no_lookup absent]

theorem Descriptor.repeat_peer (ok : selected dec ver d.wire = some r) (h : Forward i r)
    (present : i.lookup = some row) (staged : StagedPeer l m r)
    (active : peers m l.lookup = row.active)
    (seen : alreadyKnown (peerAt m l.view.base) (peers m l.lookup) = true) :
    reference dec ver i l.descriptor =
      ⟨NodeAdd.reference i.table (OnAddNode.routed d.wire r (accepted_key ok)),some row,none⟩ := by
  rw [Descriptor.routed ok h]
  apply known present
  rw [staged.read d.wire (accepted_key ok),active] at seen
  exact seen

theorem Descriptor.new_peer (ok : selected dec ver d.wire = some r) (h : Forward i r)
    (present : i.lookup = some row) (staged : StagedPeer l m r)
    (before : lookupAt m l.lookup = row)
    (self : m.node l.selfId.base = i.table.localId)
    (unseen : alreadyKnown (peerAt m l.view.base) (peers m l.lookup) = false)
    {id : Nat → BitVec 8} (identity : Encodes id (decodedId r)) :
    let next := insertion m l.selfId.base l.lookup l.view.base
    Equivalent
      ⟨NodeAdd.reference i.table (OnAddNode.routed d.wire r (accepted_key ok)),
        some {row with found := row.found + 1, active := next.2},
        EmitFound.reference i.capacity i.used id r.record⟩
      (reference dec ver i l.descriptor) := by
  have target : m.node l.lookup = row.target := congrArg Lookup.target before
  have active : peers m l.lookup = row.active := congrArg Lookup.active before
  have peer := staged.read d.wire (accepted_key ok)
  rw [peer,active] at unseen
  dsimp only [insertion]
  rw [Descriptor.routed ok h,self,target,peer,active]
  exact fresh_result present (padding_size l m) identity unseen

end Discv5.NodesRecord
