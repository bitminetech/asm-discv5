import ImportedProofs.Discv5ENRDecode.ARM64ExpandExit

namespace Discv5.ENRDecode.ARM64.Expand

open Arm64
open Crypto.Baseline (Region)
open Crypto.Secp256k1 Crypto.Secp256k1.Decompress.ARM64
open Crypto.Secp256k1.ModPow.ARM64 (wrapperCode multiplierCode)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid disjoint_subsets)

set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

open Crypto.ARM64.Imported (InstructionObservation runDecoded caller_region_contains_offset)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append saveCode save_code_events frameEnterEvents)
open Crypto.Poly1305.ARM64 (callerEnter)
open Crypto.Secp256k1.ModPow.ARM64 (mask_aligned)
open Crypto.HMACSHA256 (stackRegion_aligned)
open Curve (after take_span)

variable {b : BitVec 64} {s u : State} {mark : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation}


attribute [local irreducible] inputBytes LiftX.lift

set_option maxHeartbeats 5200000 in
theorem full (c : Invocation b s) (d : Data mark known b s) :
    ∃ t events, LinkedExecution (imagesAt b) s events t ∧ SerialResult s t ∧
      events.length ≤ stepBound ∧ ReplayReady mark known (events.map observationAccesses) ∧
      (t.readReg64 .x0 = 0 → ∀ i < 64, after known events (s.readReg64 .x1 + BitVec.ofNat 64 i)) := by
  obtain ⟨u,tr,path,obs,r⟩ := c.run_lift
  have h := obs.bound
  obtain ⟨step,test⟩ := c.test_lift path r
  have front := path.append step
  obtain ⟨ready,point⟩ := front_ready c d obs u
  have record (e) (he : e ∈ liftEvents s) : e ∈ (liftEvents s ++ tr) ++ gateTrace u :=
    List.mem_append_left _ (List.mem_append_left _ he)
  cases ok : LiftX.lift (inputBytes s) with
  | none =>
    have bad := c.rejected test ok
    obtain ⟨last,ret⟩ := c.exit_path front bad
    refine ⟨_,_,front.append last,serial_of_returned bad ret,?_,
      concat ready (exit_ready c front bad record _ _),?_⟩
    · have k := fixed_bound s u (tested u) u (tested u)
      simp only [List.length_append,stepBound]
      omega
    · rw [ret.status,(test.reject ok).1]
      intro eq
      contradiction
  | some q =>
    obtain ⟨v,a,p,x,bound,aff,lo,hi⟩ := convert c
      (d.later ((liftEvents s ++ tr) ++ gateTrace u)) front test ok (point (by rw [ok]; exact Option.some_ne_none _))
    have mid := front.append p
    obtain ⟨write,result⟩ := c.write_output mid ok x
    obtain ⟨stores,publish⟩ := serialize_ready c mid x lo hi
    have endPath := mid.append write
    obtain ⟨last,ret⟩ := c.exit_path endPath result
    refine ⟨_,_,endPath.append last,serial_of_returned result ret,?_,?_,?_⟩
    · have k := fixed_bound s u (tested u) v (serialized v)
      simp only [List.length_append,stepBound]
      omega
    · have saved := exit_ready c endPath result (fun e he =>
        List.mem_append_left _ (List.mem_append_left _ (record e he))) mark known
      have joined := concat ready aff
      apply concat _ saved
      apply concat joined
      unfold after
      rw [List.map_append,replayWritten_append]
      exact stores
    · intro _ i fit
      obtain ⟨e,m,w⟩ := publish i fit
      exact replayWritten_iff.mpr (.inr ⟨_,List.mem_map_of_mem
        (List.mem_append_left _ (List.mem_append_right _ m)),w⟩)

theorem execute (h : Loan s) :
    ∃ t events, LinkedExecution (imagesAt s.pc) s events t ∧ SerialResult s t ∧
      events.length ≤ stepBound ∧ (t.readReg64 .x0 = 0 → ∀ i < 64, t.mem.isLazyFree
        (s.readReg64 .x1 + BitVec.ofNat 64 i) = false) := by
  obtain ⟨u,events,path,result,bound,ready,writes⟩ := full h.invocation h.data
  obtain ⟨t,run,serial,eager⟩ := recover h path result ⟨ready,writes⟩
  exact ⟨t,events,run,serial,bound,eager⟩

end Discv5.ENRDecode.ARM64.Expand
