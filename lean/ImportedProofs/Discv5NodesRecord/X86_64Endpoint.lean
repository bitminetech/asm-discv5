import Proofs.Discv5NodesRecordX86_64EndpointLoad
import Proofs.Discv5NodesRecordResident
import Proofs.Discv5OnAddNodeX86_64Snapshot
import ImportedProofs.Discv5NodesRecord.X86_64Pass
import Proofs.Discv5NodesRecordX86_64Return
import Proofs.Discv5NodesRecordX86_64Endpoint
import Proofs.Discv5OnAddNodeStable

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.X86_64 (atBase)
open X86
open Discv5.NodeAdd.X86_64 (continuation Nonvolatile)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {s u : Cpu}

open Discv5.OnAddNode (RecordAt Published selected)
open Discv5.Bucket.X86_64 (offset_in writeN_outside read_write_word)

open Discv5.OnAddNode.X86_64 (reader)

structure EndpointResume {l : Layout} (desc : Descriptor l) (s t : Cpu)
    (r : ENRDecode.CheckedRecord) : Prop where
  ok : selected decompressKey verifySignature desc.wire = some r
  resident : Resident desc r t.mem.read
  retained : Retained desc s t
  pc : t.rip = sitePC s.rip 45
  live : t.ms = none
  sp : t.regs.rsp = l.saved.base
  status : t.regs.rax = (endpointOf r).1
  result : (reader t).endpoint l.endpointBuffer.base = (endpointOf r).2
  work : t.regs.r15 = l.workspace.base
  request : t.regs.rbp = l.request.base
  lookup : t.regs.r12 = l.lookup
  platform : Crypto.X86_64.platformState t = Crypto.X86_64.platformState s

theorem EndpointSite.run (proof : Equal ENREndpoint.X86_64.requirements)
    {r : ENRDecode.CheckedRecord} {g : ENREndpoint.X86_64.Grants} (site : EndpointSite d s u r) (v : l.Valid)
    (target : l.target = .x86_64)
    (h : HeaderEntry l s) (load : EndpointLoad l g s) :
    ENREndpoint.X86_64.Entry g u ∧
    ∃ t events, ENREndpoint.X86_64.Completed u t events ∧ events.length ≤ 32 ∧
      Unchanged l (reader t) (reader u) ∧ EndpointResume d s t r ∧
      ∀ a, ¬l.endpointBuffer.Contains a → t.mem.read a = u.mem.read a := by
  have entry : ENREndpoint.X86_64.Entry g u :=
    endpoint_access v h load site.retained site.pc site.ret
      site.live site.sp site.src site.dst
  refine ⟨entry,?_⟩
  have before : Resident d r u.mem.read := ⟨site.raw,site.pub⟩
  obtain ⟨t,events,done,steps,kept,sp,result,frame⟩ :=
    endpoint_run (l := l) proof site.src site.dst site.pub entry
  have retained : Retained d s t := by
    refine ⟨fun a out => (frame a ?_).trans (site.retained.cells a out)⟩
    exact fun hit => out.work ((Layout.endpoint_output v).2 a hit)
  have restore : t.regs.rsp = l.saved.base := by
    have eq := Layout.savedSP l
    rw [target] at eq
    rw [sp,site.sp,← eq]
    exact BitVec.sub_add_cancel _ _
  have unchanged : Unchanged l (reader t) (reader u) := by
    intro a hit
    have fixed : FixedByte l a := hit
    exact frame a (fixed.endpoint v)
  refine ⟨t,events,done,steps,unchanged,⟨site.ok,?_,retained,done.2.1.trans site.ret,done.2.2,
    restore,congrArg Prod.fst result,congrArg Prod.snd result,
    ?_,?_,?_,?_⟩,frame⟩
  · exact before.preserve v (OnAddNode.valid_length site.ok).2 (accepted_key site.ok)
      (fun a hit => frame a (hit.outside_endpoint v))
  · exact (congrArg (fun z => z.regs.r15) kept).trans site.work
  · exact (congrArg (fun z => z.regs.rbp) kept).trans site.request
  · exact (congrArg (fun z => z.regs.r12) kept).trans site.lookup
  · exact (congrArg Crypto.X86_64.platformState kept).trans site.platform

end Discv5.NodesRecord.X86_64
