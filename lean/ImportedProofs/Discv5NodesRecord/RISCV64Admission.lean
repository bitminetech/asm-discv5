import ImportedProofs.Discv5NodesRecord.RISCV64Dispatch
import ImportedProofs.Discv5NodesRecord.RISCV64Filter
import Equal.Discv5ENREndpointRISCV64

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

/-- Entry-time permissions for the endpoint and the request filters. -/
structure AdmitLoad (l : Layout) (p : Placement) (base : Address) (s : Machine) where
  distinct : ∀ a b, FixedByte l a → l.workspace.Contains b → p.physical a = p.physical b → a = b
  separate : ∀ a b, FixedByte l a → l.childStack.Contains b ∨ (stack s).Contains b →
    p.physical a ≠ p.physical b
  aligned : Sail.BitVec.access (childPC base .endpoint) 0 = 0#1
  normal : ∀ a, l.endpointBuffer.Contains a → p.ordinary (p.physical a)
  resident : ∀ a b, ResidentByte l a → l.endpointBuffer.Contains b →
    p.physical b = p.physical a → False
  endpoint : EndpointLoad l p s base
  port : ∀ t, Live p s t → WordRead p t ((l.workspace.base+13240#64)+0#64)
  distance : DistanceLoad l p s base
  distPC : Sail.BitVec.access (childPC base .distance) 0 = 0#1
  count : ∀ t, Live p s t → ByteRead p (put t .nextPC (fallPC base 80)) (l.request.base+136#64)
  halfwords : ∀ a, OnAddNode.Inside (⟨a,2⟩ : Region) l.request → a.toNat % 2 = 0 →
    ∀ t, Live p s t → HalfRead p t a
  selfId : ∀ t, Live p s t → WordRead p (put t .nextPC (fallPC base 88)) (l.workspace.base+8#64)
  selfPC : Sail.BitVec.access (childPC base .equal) 0 = 0#1
  compareId : SelfLoad l p s base

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {u t : Machine} {r : ENRDecode.CheckedRecord} {q : Request}

theorem EndpointSite.check (site : EndpointSite d p base s u r)
    (e : FrontLoad d p base s linked) (g : AdmitLoad l p base s)
    (before : Unchanged l (reader p u) (reader p s)) :
    ENREndpoint.RISCV64.Entry (endpointPlacement p u) u ∧
    ∃ b trace, ENREndpoint.RISCV64.Completed u b trace ∧ trace.length ≤ 32 ∧
      EndpointResume d p base s b r ∧ Unchanged l (reader p b) (reader p s) ∧
      ((∃ t, BodyReplay base (link s) b (gateTrace l base r) t ∧
          Checkpoint d p base s t r 75 ∧ Unchanged l (reader p t) (reader p s) ∧
          (endpointOf r).1 ≠ 0#64 ∧ 1024 < (endpointOf r).2.port.toNat) ∨
       (∃ t, BodyReplay base (link s) b (gateTrace l base r) t ∧
          Checkpoint d p base s t r 133 ∧ Unchanged l (reader p t) (reader p s) ∧ ¬HasEndpoint r ∧ ∀ i, Bypass i r)) := by
  have apart (a b : Address) (fixed : FixedByte l a) (hit : l.endpointBuffer.Contains b)
      (eqAddr : p.physical b = p.physical a) : False := by
    have same := g.distinct a b fixed ((Layout.view_inside e.valid).2 b
      ((Layout.endpoint e.valid).2 b hit)) eqAddr.symm
    exact fixed.endpoint e.valid (same.symm ▸ hit)
  obtain ⟨entry,b,trace,done,count,same,resume,_⟩ :=
    EndpointSite.run RISCV64.discv5_enr_endpoint.equal site e.valid g.normal g.resident apart e.header g.endpoint
  have stable := same.trans before
  refine ⟨entry,b,trace,done,count,resume,stable,?_⟩
  rcases EndpointResume.decide_port resume e.header e.returnSite
      (fun t k m => g.port t (after_local resume.live k m)) with pass | reject
  · obtain ⟨t,path,next,mem,ok,port⟩ := pass
    exact .inl ⟨t,path,next,(unchanged_mem mem).trans stable,ok,port⟩
  · obtain ⟨closed,bad,t,path,next,mem⟩ := reject
    exact .inr ⟨t,path,next,(unchanged_mem mem).trans stable,closed,bad⟩

end Discv5.NodesRecord.RISCV64
