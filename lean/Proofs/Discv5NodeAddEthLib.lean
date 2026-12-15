import Reference.Discv5NodeAdd

namespace Discv5.NodeAdd

open EthLib.Networking.Enr (Enr)
open Discv5.ENREndpoint

theorem routingRead_eq (v : Except EthLib.Networking.Enr.EnrError (Option α)) :
    routingRead v = .ok (Discv5.ENRDecode.optionalField v) := by
  cases v <;> rfl

set_option linter.unusedSimpArgs false in
theorem udp_projection_eq {r : Enr} {fields : RecordFields}
    {ip4 : Option (Vector UInt8 4)} {ip6 : Option (Vector UInt8 16)}
    {udp4 udp6 : Option UInt16} (layout : RoutingLayout r fields ip4 ip6 udp4 udp6) :
    udpProjection r = .ok (Discv5.ENREndpoint.reference fields) := by
  unfold udpProjection
  simp only [routingRead_eq]
  rw [layout.readIp,layout.readIp6,layout.readUdp,layout.readUdp6]
  change Except.ok (projectEndpoints (ip4.map (⟨·, none, udp4, none⟩),
    ip6.map (⟨·, none, udp6.or udp4, none⟩))) = _
  congr 1
  obtain ⟨_,_,_,_,h4,h6,hu,hu6,a4,a6l,a6h,p4,p6⟩ := layout
  cases ip4 <;> cases ip6 <;> cases udp4 <;> cases udp6 <;>
    by_cases zero4 : fields.port4 = 0#64 <;> by_cases zero6 : fields.port6 = 0#64 <;>
    simp_all [projectEndpoints,udpEndpoint4,udpEndpoint6,Discv5.ENREndpoint.reference,
      accepts4,accepts6,selectedPort6,Option.bind,Option.or,Option.orElse,bind,Alternative.orElse]

/-- A record satisfying the original successful-read contract retains its
exact endpoint projection and all its field constraints. -/
theorem RoutingLayout.ofDecoded {r : Enr} {fields : RecordFields}
    {ip4 : Option (Vector UInt8 4)} {ip6 : Option (Vector UInt8 16)}
    {udp4 udp6 : Option UInt16} (d : DecodedLayout r fields ip4 ip6 udp4 udp6) :
    RoutingLayout r fields ip4 ip6 udp4 udp6 :=
  ⟨by rw [d.readIp]; rfl, by rw [d.readIp6]; rfl, by rw [d.readUdp]; rfl, by rw [d.readUdp6]; rfl,
    d.hasIp, d.hasIp6, d.hasUdp, d.hasUdp6, d.valuesIp, d.valuesIp6Low, d.valuesIp6High,
    d.valuesUdp, d.valuesUdp6⟩

theorem projection_of_decoded {r : Enr} {fields : RecordFields}
    {ip4 : Option (Vector UInt8 4)} {ip6 : Option (Vector UInt8 16)}
    {udp4 udp6 : Option UInt16} (d : DecodedLayout r fields ip4 ip6 udp4 udp6) :
    udpProjection r = .ok (projectEndpoints (ip4.map (⟨·, none, udp4, none⟩),
      ip6.map (⟨·, none, udp6.or udp4, none⟩))) := by
  unfold udpProjection
  rw [d.readIp, d.readIp6, d.readUdp, d.readUdp6]
  rfl

theorem record_write_fits (record : CheckedRecord) (fits : record.bytes.length≤300) :
    144+record.bytes.length ≤ Discv5.Reference.NodeCount.slotSize := by
  change 144+record.bytes.length≤448
  omega

theorem payload_preserves_marker (record : CheckedRecord) (endpoint : Endpoint) (prior : Nat → UInt8) :
    setPayload record endpoint prior 104 = prior 104 := by
  simp [setPayload]

theorem payload_preserves_bucket (record : CheckedRecord) (endpoint : Endpoint) (prior : Nat → UInt8) :
    setPayload record endpoint prior 105 = prior 105 := by
  simp [setPayload]

end Discv5.NodeAdd
