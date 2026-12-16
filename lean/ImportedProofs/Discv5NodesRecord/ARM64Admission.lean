import ImportedProofs.Discv5NodesRecord.ARM64Dispatch
import ImportedProofs.Discv5NodesRecord.ARM64Filter
import Equal.Discv5ENREndpointARM64

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Arm64 Crypto.ARM64.Imported
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.ENRDecode.ARM64 (Invocation ScheduledResult instructionCeiling)
open Discv5.Hash.ARM64 (stationary)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.ARM64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

/-- Entry-time permissions for the endpoint and the request filters. -/
structure AdmitLoad (l : Layout) (s : State) where
  endpoint : EndpointLoad l s
  port : s.mem.canRead (l.workspace.base+13240#64) 8 = true
  distance : DistanceLoad l s
  count : s.mem.canRead (l.request.base+136#64) 1 = true
  halfwords : ∀ a, OnAddNode.Inside (⟨a,2⟩ : Region) l.request → a.toNat % 2 = 0 →
    s.mem.canRead a 2 = true
  selfId : s.mem.canRead (l.workspace.base+8#64) 8 = true
  compareId : SelfLoad l s

variable {l : Layout} {d : Descriptor l} {s : State} {images : Binding} {u t : State} {r : ENRDecode.CheckedRecord} {q : Request}

theorem EndpointSite.check (site : EndpointSite d s u r)
    (e : FrontLoad d s images) (g : AdmitLoad l s)
    (before : Unchanged l (reader u) (reader s)) :
    ENREndpoint.ARM64.Entry u ∧
    ∃ b trace, ENREndpoint.ARM64.Completed u b trace ∧ trace.length ≤ 23 ∧
      EndpointResume d s b r ∧ Unchanged l (reader b) (reader s) ∧
      ((∃ t, Replay s.pc (continuation s) b (gateTrace l s.pc r) t ∧
          Checkpoint d s t r 61 ∧ Unchanged l (reader t) (reader s) ∧
          (endpointOf r).1 ≠ 0#64 ∧ 1024 < (endpointOf r).2.port.toNat) ∨
       (∃ t, Replay s.pc (continuation s) b (gateTrace l s.pc r) t ∧
          Checkpoint d s t r 112 ∧ Unchanged l (reader t) (reader s) ∧ ¬HasEndpoint r ∧ ∀ i, Bypass i r)) := by
  obtain ⟨entry,b,trace,done,count,same,resume,_⟩ :=
    EndpointSite.run ARM64.discv5_enr_endpoint.equal site e.valid e.header g.endpoint
  have stable := same.trans before
  refine ⟨entry,b,trace,done,count,resume,stable,?_⟩
  rcases EndpointResume.decide_port e.valid resume e.header e.returnSite
      (resume.reads _ _ g.port) with pass | reject
  · obtain ⟨t,path,next,mem,ok,port⟩ := pass
    exact .inl ⟨t,path,next,(unchanged_mem mem).trans stable,ok,port⟩
  · obtain ⟨closed,bad,t,path,next,mem⟩ := reject
    exact .inr ⟨t,path,next,(unchanged_mem mem).trans stable,closed,bad⟩

end Discv5.NodesRecord.ARM64
