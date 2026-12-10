import Proofs.Discv5SetEndpointARM64PublicIP
import Proofs.Discv5SetEndpointARM64UDPInput
import Proofs.Discv5SetEndpointARM64Deterministic
import Equal.Discv5StoreBEARM64

namespace Discv5.SetEndpoint.ARM64

open Arm64

/-- After the address update, the actual UDP table calls have equal public
inputs when the two callers have equal public facts and ports. -/
theorem udp_child_public {s u beforeS beforeU midS midU : State} {v6 : Bool}
    (es : Entry s) (eu : Entry u) (same : IPPublic s u)
    (portSame : port s = port u)
    (ipS : IPDone s beforeS v6) (ipU : IPDone u beforeU v6)
    (storedS : StoredPort s beforeS midS v6) (storedU : StoredPort u beforeU midU v6)
    (nzS : port s ≠ 0#64) (nzU : port u ≠ 0#64) :
    Discv5.EntrySet.ARM64.SamePublic (udpLinked s midS) (udpLinked u midU) := by
  have argsS := udp_registers storedS
  have argsU := udp_registers storedU
  have rowsS := retained_rows es ipS storedS
  have rowsU := retained_rows eu ipU storedU
  have keyS := udp_pair es storedS nzS
  have keyU := udp_pair eu storedU nzU
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change entrySetPC s.pc = entrySetPC u.pc
    rw [same.pc]
  · change midS.sp = midU.sp
    rw [storedS.sp, storedU.sp]
    simp [localSP, same.sp]
  · change sitePC s.pc 49+4#64 = sitePC u.pc 49+4#64
    rw [same.pc]
  · simp [Discv5.EntrySet.ARM64.stateAddress, argsS.1, argsU.1, same.statePointer]
  · rw [argsS.2.1, argsU.2.1]
    simp [udpKey, literalRegion, same.pc]
  · rw [argsS.2.2, argsU.2.2]
    simp [portBuffer, localSP, portSame, same.sp]
  · rw [keyS, keyU]
    cases v6 <;> rfl
  · rw [rowsS.2, rowsU.2]
    exact after_address_keys es eu same v6

/-- Every retirement in the linked UDP table call has the verified callee's
concrete entry grants. -/
theorem udp_child_grants {initial before mid t : State} {v6 : Bool}
    {events : List Discv5.EntrySet.ARM64.Event} (entry : Entry initial)
    (ip : IPDone initial before v6) (stored : StoredPort initial before mid v6)
    (done : Discv5.EntrySet.ARM64.Completed (udpLinked initial mid) t events) :
    ∀ event ∈ events, Discv5.EntrySet.ARM64.Granted (udpLinked initial mid) event :=
  (_root_.ARM64.discv5_entry_set.equal.memorySafety _ _ _ (udp_entry entry ip stored) done).1

theorem after_endpoint_outcome {s u : State} (es : Entry s) (eu : Entry u)
    (same : IPPublic s u) (v6 : Bool)
    (sf : family s = if v6 then 6#64 else 4#64)
    (uf : family u = if v6 then 6#64 else 4#64)
    (portSame : port s = port u) (nzS : port s ≠ 0#64) (nzU : port u ≠ 0#64) :
    (afterEndpoint s v6).1 = (afterEndpoint u v6).1 := by
  obtain ⟨_, cas⟩ := configure es
  obtain ⟨_, cbs⟩ := dispatch es cas
  obtain ⟨_, _, _, ipS, _, _⟩ := address_call es _root_.ARM64.discv5_entry_set.equal v6 sf cbs
  obtain ⟨_, _, _, storedS, _, _⟩ := store_port es _root_.ARM64.discv5_store_be.equal v6 ipS nzS
  obtain ⟨_, cau⟩ := configure eu
  obtain ⟨_, cbu⟩ := dispatch eu cau
  obtain ⟨_, _, _, ipU, _, _⟩ := address_call eu _root_.ARM64.discv5_entry_set.equal v6 uf cbu
  obtain ⟨_, _, _, storedU, _, _⟩ := store_port eu _root_.ARM64.discv5_store_be.equal v6 ipU nzU
  have pub := udp_child_public es eu same portSame ipS ipU storedS storedU nzS nzU
  have decision := (Discv5.EntrySet.ARM64.same_public_outcome pub).2.2
  rw [(retained_rows es ipS storedS).2, (retained_rows eu ipU storedU).2,
    udp_pair es storedS nzS, udp_pair eu storedU nzU] at decision
  unfold afterEndpoint Discv5.EntrySet.update
  rw [decision]
  cases Discv5.EntrySet.decideUpdate (afterAddress u v6).2 (portRow u v6).key <;> rfl

/-- Positive-port executions have identical native retirements when public
inputs agree, without requiring equal IP or existing table value bytes. -/
theorem positive_public_trace {s u t v : State} {left right : List Event}
    (es : Entry s) (eu : Entry u) (same : IPPublic s u) (v6 : Bool)
    (sf : family s = if v6 then 6#64 else 4#64)
    (uf : family u = if v6 then 6#64 else 4#64)
    (portSame : port s = port u) (nzS : port s ≠ 0#64) (nzU : port u ≠ 0#64)
    (first : Completed s t left) (second : Completed u v right) : left = right := by
  obtain ⟨cs, cas⟩ := configure es
  obtain ⟨ds, cbs⟩ := dispatch es cas
  obtain ⟨is, ipEventsS, ips, readyS, _, ipDoneS⟩ :=
    address_call es _root_.ARM64.discv5_entry_set.equal v6 sf cbs
  obtain ⟨bs, beEventsS, bes, storedS, _, storeTraceS⟩ :=
    store_port es _root_.ARM64.discv5_store_be.equal v6 readyS nzS
  obtain ⟨us, udpEventsS, udps, udpReadyS, _, udpDoneS⟩ :=
    udp_call es _root_.ARM64.discv5_entry_set.equal readyS storedS nzS
  obtain ⟨ts, tailS, pcS, liveS, _, _, _, _⟩ := positive_finish es sf nzS udpReadyS
  obtain ⟨cu, cau⟩ := configure eu
  obtain ⟨du, cbu⟩ := dispatch eu cau
  obtain ⟨iu, ipEventsU, ipu, readyU, _, ipDoneU⟩ :=
    address_call eu _root_.ARM64.discv5_entry_set.equal v6 uf cbu
  obtain ⟨bu, beEventsU, beu, storedU, _, storeTraceU⟩ :=
    store_port eu _root_.ARM64.discv5_store_be.equal v6 readyU nzU
  obtain ⟨uu, udpEventsU, udpu, udpReadyU, _, udpDoneU⟩ :=
    udp_call eu _root_.ARM64.discv5_entry_set.equal readyU storedU nzU
  obtain ⟨tu, tailU, pcU, liveU, _, _, _, _⟩ := positive_finish eu uf nzU udpReadyU
  have ipSame := ip_child_trace es eu same v6 ipDoneS ipDoneU
  have storeSame : beEventsS = beEventsU := by
    rw [storeTraceS, storeTraceU]
    simp [portBuffer, localSP, same.pc, same.sp, portSame]
  have udpSame := _root_.ARM64.discv5_entry_set.equal.publicTrace _ _ _ _ _ _
    (udp_entry es readyS storedS) (udp_entry eu readyU storedU)
    (udp_child_public es eu same portSame readyS readyU storedS storedU nzS nzU) udpDoneS udpDoneU
  have runS := (prologue es).append (cs.append (ds.append (ips.append (bes.append (udps.append tailS)))))
  have runU := (prologue eu).append (cu.append (du.append (ipu.append (beu.append (udpu.append tailU)))))
  have witnessS : Completed s ts _ := ⟨runS, pcS, liveS⟩
  have witnessU : Completed u tu _ := ⟨runU, pcU, liveU⟩
  rw [(completed_unique es first witnessS).2, (completed_unique eu second witnessU).2,
    ipSame, storeSame, udpSame]
  cases v6 <;>
    simp [setupEvents, saveEvents, dispatchEvents, ipPrefixEvents, portSetupEvents,
      portDecisionEvents, finishTrace, restoreTrace, restoreAccess, marked, localSP,
      endpointRegion, same.pc, same.sp, same.endpointPointer, sf, uf]

end Discv5.SetEndpoint.ARM64
