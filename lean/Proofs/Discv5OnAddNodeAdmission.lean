import Proofs.Discv5OnAddNodeReadback

namespace Discv5.OnAddNode

open ENRDecode (CheckedRecord)

variable {decompress : Decompress} {verify : Verify} {wire : ByteArray} {r : CheckedRecord}

theorem valid_length (accepted : selected decompress verify wire = some r) :
    0 < wire.size ∧ wire.size ≤ 300 := by
  obtain ⟨bound, decoded, _⟩ := selection.mp accepted
  refine ⟨Nat.pos_of_ne_zero ?_, bound⟩
  intro zero
  have empty : wire = ByteArray.empty := by
    cases wire with
    | mk data =>
      have : data.size = 0 := zero
      rw [Array.size_eq_zero_iff.mp this]
      rfl
  rw [empty] at decoded
  have invalid : (EthLib.Networking.Enr.decode ByteArray.empty).toOption = none := by rfl
  rw [decoded] at invalid
  contradiction

/-- Facts used at the call from the event handler to Node Add. The record,
key and ID must describe the bytes that the decoder authenticated. -/
structure Admission (wire : ByteArray) (r : CheckedRecord) (record : NodeAdd.CheckedRecord)
    (seq : BitVec 64) (endpoint : ENREndpoint.RecordFields) : Prop where
  bound : 0 < wire.size ∧ wire.size ≤ 300
  decoded : EthLib.Networking.Enr.decode wire = .ok r.record
  identity : NodeAdd.CheckedProvenance record
  sequence : seq = BitVec.ofNat 64 r.record.seq.toNat
  routing : NodeAdd.RoutingLayout r.record endpoint r.ipv4 r.ipv6 r.udp4 r.udp6
  original : record.bytes = wire.data.toList
  recordEq : record.enr = r.record

theorem admitted (law : PointLaw decompress) (accepted : selected decompress verify wire = some r)
    (size : r.publicKey.size = 33) :
    Admission wire r (routed wire r size) (BitVec.ofNat 64 r.record.seq.toNat) (fields r) := by
  obtain ⟨_, parsed, verified⟩ := selection.mp accepted
  exact ⟨valid_length accepted, parsed, provenance law accepted size, rfl,
    routing (authentication verified), rfl, rfl⟩

theorem ignored {table : NodeAdd.Table} (rejected : selected decompress verify wire = none) :
    reference decompress verify table wire = .omit := by
  simp [reference, rejected]

theorem no_route {table : NodeAdd.Table} (accepted : selected decompress verify wire = some r)
    (missing : (ENREndpoint.reference (fields r)).1 = 0) :
    reference decompress verify table wire = .omit := by
  obtain ⟨size, result, route⟩ := route_reference accepted table
  rw [result, NodeAdd.reference, routed]
  simp only [route]
  simp [missing]

structure RecordAt (m : Octets) (wire : ByteArray) : Prop where
  capacity : word64 m 0 = 328#64
  offset : word64 m 8 = 24#64
  count : word64 m 16 = BitVec.ofNat 64 wire.size
  payload : Slice m 24 wire.data.toList

theorem RecordAt.recover {m : Octets} (record : RecordAt m wire) :
    (List.range wire.size).map (fun i => UInt8.ofBitVec (m (24+i))) = wire.data.toList := by
  apply List.ext_getElem (by rw [List.length_map, List.length_range, Array.length_toList]; rfl)
  intro i _ hi
  rw [List.getElem_map, List.getElem_range, record.payload i hi]

end Discv5.OnAddNode
