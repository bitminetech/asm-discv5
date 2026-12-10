import Proofs.Discv5SetEndpointARM64PublicIP
import Proofs.Discv5SetEndpointARM64Deterministic

namespace Discv5.SetEndpoint.ARM64

open Arm64

/-- Zero-port executions have identical retirements for equal public inputs,
even when the endpoint address and stored table values differ. -/
theorem zero_public_trace {s u t v : State} {left right : List Event}
    (es : Entry s) (eu : Entry u) (same : IPPublic s u) (v6 : Bool)
    (sf : family s = if v6 then 6#64 else 4#64)
    (uf : family u = if v6 then 6#64 else 4#64)
    (sz : port s = 0#64) (uz : port u = 0#64)
    (first : Completed s t left) (second : Completed u v right) : left = right := by
  obtain ⟨cs, cas⟩ := configure es
  obtain ⟨ds, cbs⟩ := dispatch es cas
  obtain ⟨is, childS, ips, readyS, _, completeS⟩ :=
    address_call es _root_.ARM64.discv5_entry_set.equal v6 sf cbs
  obtain ⟨ts, tailS, pcS, liveS, _, _, _, _⟩ := zero_port_finish es v6 sf sz readyS
  obtain ⟨cu, cau⟩ := configure eu
  obtain ⟨du, cbu⟩ := dispatch eu cau
  obtain ⟨iu, childU, ipu, readyU, _, completeU⟩ :=
    address_call eu _root_.ARM64.discv5_entry_set.equal v6 uf cbu
  obtain ⟨tu, tailU, pcU, liveU, _, _, _, _⟩ := zero_port_finish eu v6 uf uz readyU
  have children := ip_child_trace es eu same v6 completeS completeU
  have runS := (prologue es).append (cs.append (ds.append (ips.append tailS)))
  have runU := (prologue eu).append (cu.append (du.append (ipu.append tailU)))
  have witnessS : Completed s ts _ := ⟨runS, pcS, liveS⟩
  have witnessU : Completed u tu _ := ⟨runU, pcU, liveU⟩
  rw [(completed_unique es first witnessS).2, (completed_unique eu second witnessU).2, children]
  cases v6 <;>
    simp [setupEvents, saveEvents, dispatchEvents, ipPrefixEvents, portSetupEvents,
      portDecisionEvents, finishTrace, restoreTrace, restoreAccess, marked, localSP,
      endpointRegion, same.pc, same.sp, same.endpointPointer, sf, uf]

end Discv5.SetEndpoint.ARM64
