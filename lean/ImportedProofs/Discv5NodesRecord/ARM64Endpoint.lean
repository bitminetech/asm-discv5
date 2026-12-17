import Proofs.Discv5NodesRecordARM64EndpointLoad
import Proofs.Discv5NodesRecordResident
import Proofs.Discv5OnAddNodeARM64Snapshot
import ImportedProofs.Discv5NodesRecord.ARM64Pass
import Proofs.Discv5NodesRecordARM64Return
import Proofs.Discv5NodesRecordARM64Endpoint
import Proofs.Discv5OnAddNodeStable

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.ARM64 (atBase)
open Arm64
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {s u : State}

open Discv5.OnAddNode (RecordAt Published selected)

open Discv5.OnAddNode.ARM64 (reader)

structure EndpointResume {l : Layout} (desc : Descriptor l) (s t : State)
    (r : ENRDecode.CheckedRecord) : Prop where
  ok : selected decompressKey verifySignature desc.wire = some r
  staging : StageBytes desc s t.mem
  resident : Resident desc r t.mem.read8
  retained : Retained l s t
  pc : t.pc = sitePC s.pc 55
  live : t.status = .Running
  sp : t.sp = l.childSP
  status : t.readReg64 .x0 = (endpointOf r).1
  result : (reader t).endpoint l.endpointBuffer.base = (endpointOf r).2
  work : t.readReg64 (.gpr 28) = l.workspace.base
  request : t.readReg64 (.gpr 20) = l.request.base
  lookup : t.readReg64 (.gpr 21) = l.lookup
  platform : NodeFind.ARM64.keptMachine t = NodeFind.ARM64.keptMachine s
  fixed : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)
  reads : Reads s.mem t.mem

theorem EndpointSite.run (proof : Equal ENREndpoint.ARM64.requirements)
    {r : ENRDecode.CheckedRecord} (site : EndpointSite d s u r) (v : l.Valid)
    (h : HeaderEntry l s) (load : EndpointLoad l s) :
    ENREndpoint.ARM64.Entry u ∧
    ∃ t events, ENREndpoint.ARM64.Completed u t events ∧ events.length ≤ 23 ∧
      Unchanged l (reader t) (reader u) ∧ EndpointResume d s t r ∧
      ∀ a, ¬l.endpointBuffer.Contains a → t.mem.cells a = u.mem.cells a := by
  have entry : ENREndpoint.ARM64.Entry u :=
    endpoint_access v h load site.retained site.reads site.pc site.ret
      site.live site.sp site.src site.dst
  refine ⟨entry,?_⟩
  have before : Resident d r u.mem.read8 := ⟨site.raw,site.pub⟩
  obtain ⟨t,events,done,steps,kept,result,frame,perm⟩ :=
    endpoint_run (l := l) proof site.src site.dst site.pub entry
  have retained : Retained l s t := by
    refine ⟨fun a out => (frame a ?_).trans (site.retained.cells a out),
      fun a => (perm a).trans (site.retained.perm a)⟩
    exact fun hit => out.view v ((Layout.endpoint v).2 a hit)
  have unchanged : Unchanged l (reader t) (reader u) := by
    intro a hit
    have fixed : FixedByte l a := hit
    change t.mem.read8 a = u.mem.read8 a
    rw [Memory.read8,Memory.read8,frame a (fixed.endpoint v)]
  refine ⟨t,events,done,steps,unchanged,⟨site.ok,?_,?_,retained,done.2.1.trans site.ret,done.2.2,
    (congrArg State.sp kept).trans site.sp,congrArg Prod.fst result,congrArg Prod.snd result,
    ?_,?_,?_,?_,?_,site.reads.trans (Reads.endpoint entry done)⟩,frame⟩
  · intro p hit
    have byte : ResidentByte l p := .inl hit
    rw [Memory.read8,frame p (byte.outside_endpoint v)]
    exact site.staging p hit
  · apply before.preserve v (OnAddNode.valid_length site.ok).2 (accepted_key site.ok)
    intro a hit
    rw [Memory.read8,Memory.read8,frame a (hit.outside_endpoint v)]
  · exact (congrArg (fun z => z.readReg64 (.gpr 28)) kept).trans site.work
  · exact (congrArg (fun z => z.readReg64 (.gpr 20)) kept).trans site.request
  · exact (congrArg (fun z => z.readReg64 (.gpr 21)) kept).trans site.lookup
  · exact (congrArg NodeFind.ARM64.keptMachine kept).trans site.platform
  · exact (congrArg (fun z => z.readReg64 (.gpr 18)) kept).trans site.fixed

end Discv5.NodesRecord.ARM64
