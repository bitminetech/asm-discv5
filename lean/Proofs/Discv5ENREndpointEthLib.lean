import Reference.Discv5ENREndpointEthLib

namespace Discv5.ENREndpoint

set_option linter.unusedSimpArgs false

open EthLib.Networking.Enr (Enr EnrError KEY_TCP KEY_TCP6 KEY_QUIC KEY_QUIC6 readPort)

private theorem project_decoded {r : Enr} {f : RecordFields}
    {ip : Option (Vector UInt8 4)} {ip6 : Option (Vector UInt8 16)}
    {udp udp6 : Option UInt16} (layout : DecodedLayout r f ip ip6 udp udp6)
    (tcp tcp6 quic quic6 : Option UInt16) :
    projectEndpoints (ip.map (⟨·, tcp, udp, quic⟩),
      ip6.map (⟨·, tcp6.or tcp, udp6.or udp, quic6⟩)) = reference f := by
  obtain ⟨_, _, _, _, h4, h6, hu, hu6, a4, a6l, a6h, p4, p6⟩ := layout
  cases ip <;> cases ip6 <;> cases udp <;> cases udp6 <;>
    by_cases zero4 : f.port4 = 0#64 <;> by_cases zero6 : f.port6 = 0#64 <;>
    simp_all [projectEndpoints, udpEndpoint4, udpEndpoint6, reference, accepts4, accepts6,
      selectedPort6, Option.bind, Option.or, Option.orElse, bind, Alternative.orElse]

/-- On a successfully decoded ENR whose native slots represent the checked
address and UDP fields, the native selector equals the projection of the
pinned upstream endpoint reader. Upstream validation remains explicit. -/
theorem ethlibReference_eq {r : Enr} {f : RecordFields}
    {ip : Option (Vector UInt8 4)} {ip6 : Option (Vector UInt8 16)}
    {udp udp6 : Option UInt16} (layout : DecodedLayout r f ip ip6 udp udp6)
    (valid : ∃ endpoints, r.endpoints = .ok endpoints) :
    ethlibReference r = .ok (reference f) := by
  obtain ⟨endpoints, valid⟩ := valid
  have known := valid
  unfold EthLib.Networking.Enr.Enr.endpoints at known
  rw [layout.readIp, layout.readIp6, layout.readUdp, layout.readUdp6] at known
  cases tcp : readPort r KEY_TCP <;> simp [tcp, bind, Except.bind] at known
  cases tcp6 : readPort r KEY_TCP6 <;> simp [tcp6, bind, Except.bind] at known
  cases quic : readPort r KEY_QUIC <;> simp [quic, bind, Except.bind] at known
  cases quic6 : readPort r KEY_QUIC6 <;> simp [quic6, bind, Except.bind] at known
  rw [ethlibReference, valid, ← known]
  exact congrArg Except.ok (project_decoded layout _ _ _ _)

end Discv5.ENREndpoint
