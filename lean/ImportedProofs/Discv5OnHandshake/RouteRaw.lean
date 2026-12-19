import ImportedProofs.Discv5OnHandshake.RouteLayout

namespace Discv5.OnAddNode.Handshake

structure RecordAt (m : Octets) (wire : ByteArray) : Prop where
  capacity : word64 m 0 = 324#64
  offset : word64 m 8 = 24#64
  count : word64 m 16 = BitVec.ofNat 64 wire.size
  payload : Slice m 24 wire.data.toList

theorem RecordAt.recover {m : Octets} {wire : ByteArray} (record : RecordAt m wire) :
    (List.range wire.size).map (fun i => UInt8.ofBitVec (m (24+i))) = wire.data.toList := by
  apply List.ext_getElem (by rw [List.length_map, List.length_range, Array.length_toList]; rfl)
  intro i _ hi
  rw [List.getElem_map, List.getElem_range, record.payload i hi]

theorem embedded_record {l : SendMessage.Layout} {i : OnHandshake.Input} {m : Arm64.Memory}
    (raw : OnHandshake.EmbeddedAt l i m) :
    RecordAt (OnHandshake.field m (OnHandshake.embedded l).base) i.record := by
  refine ⟨raw.capacity,raw.offset,raw.count,?_⟩
  intro j hj
  rw [Array.length_toList] at hj
  rw [Array.getElem_toList]
  exact raw.payload ⟨j,hj⟩

end Discv5.OnAddNode.Handshake
