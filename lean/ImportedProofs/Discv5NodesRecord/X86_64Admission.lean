import ImportedProofs.Discv5NodesRecord.X86_64Dispatch
import ImportedProofs.Discv5NodesRecord.X86_64Filter
import Equal.Discv5ENREndpointX86_64

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.X86_64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

/-- Entry-time permissions for the endpoint and the request filters. -/
structure AdmitLoad (l : Layout) (s : Cpu) where
  exit : canonical (sitePC s.rip 96) = true
  endpointPC : canonical (childPC s.rip .endpoint) = true
  endpointGrant : ENREndpoint.X86_64.Grants
  endpoint : EndpointLoad l endpointGrant s
  distanceGrant : LogDistance.X86_64.Authority
  distance : DistanceLoad l distanceGrant s
  distPC : canonical (childPC s.rip .distance) = true
  hitPC : canonical (sitePC s.rip 62) = true
  back : canonical (sitePC s.rip 54) = true
  selfPC : canonical (childPC s.rip .equal) = true
  selfGrant : Requirements.ByteEqual.X86_64.Authority
  compareId : SelfLoad l selfGrant s

variable {l : Layout} {d : Descriptor l} {s : Cpu} {mode : LinkLayout} {u t : Cpu} {r : ENRDecode.CheckedRecord} {q : Request}

theorem EndpointSite.check (site : EndpointSite d s u r)
    (e : FrontLoad d s mode) (g : AdmitLoad l s)
    (before : Unchanged l (reader u) (reader s)) :
    ENREndpoint.X86_64.Entry g.endpointGrant u ∧
    ∃ b trace, ENREndpoint.X86_64.Completed u b trace ∧ trace.length ≤ 32 ∧
      EndpointResume d s b r ∧ Unchanged l (reader b) (reader s) ∧
      ((∃ t, Replay s.rip (continuation s) b (gateTrace l s.rip r) t ∧
          Checkpoint d s t r 49 ∧ Unchanged l (reader t) (reader s) ∧
          (endpointOf r).1 ≠ 0#64 ∧ 1024 < (endpointOf r).2.port.toNat) ∨
       (∃ t, Replay s.rip (continuation s) b (gateTrace l s.rip r) t ∧
          Checkpoint d s t r 96 ∧ Unchanged l (reader t) (reader s) ∧ ¬HasEndpoint r ∧ ∀ i, Bypass i r)) := by
  obtain ⟨entry,b,trace,done,count,same,resume,_⟩ :=
    EndpointSite.run X86_64.discv5_enr_endpoint.equal site e.valid e.header.target e.header g.endpoint
  have stable := same.trans before
  refine ⟨entry,b,trace,done,count,resume,stable,?_⟩
  rcases EndpointResume.decide_port e.valid resume e.header e.returnSite
      g.exit with pass | reject
  · obtain ⟨t,path,next,mem,ok,port⟩ := pass
    exact .inl ⟨t,path,next,(unchanged_mem mem).trans stable,ok,port⟩
  · obtain ⟨closed,bad,t,path,next,mem⟩ := reject
    exact .inr ⟨t,path,next,(unchanged_mem mem).trans stable,closed,bad⟩

end Discv5.NodesRecord.X86_64
