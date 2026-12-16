import Proofs.Discv5NodesRecordX86_64SelfLoan
import Proofs.Discv5NodesRecordX86_64DistancePlatform
import Proofs.Discv5NodesRecordX86_64Requested
import Proofs.Discv5NodesRecordX86_64Port
import Proofs.Discv5NodesRecordResident
import Proofs.Discv5OnAddNodeX86_64Snapshot
import ImportedProofs.Discv5NodesRecord.X86_64Scan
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

variable {r : ENRDecode.CheckedRecord}


variable {i j : Site} {t : Cpu}

/-- The nested link is below the saved parent frame. Neither this write
nor a read-only callee can change the authenticated ENR or the endpoint. -/
def Linked (l : Layout) (u t : Cpu) (ret : Address) : Prop :=
  t.mem = u.mem.writeSize .q l.childSP ret

variable {ret : Address}

theorem Linked.outside (h : Linked l u t ret) (v : l.Valid) (target : l.target = .x86_64)
    (a : Address) (miss : ¬l.link.Contains a) : t.mem.read a = u.mem.read a := by
  unfold Linked at h
  rw [h]
  apply writeN_outside
  intro i hi eq
  apply miss
  rw [eq]
  exact offset_in (Layout.stack_partition v).2.1.1 (by rw [Layout.link,target]; exact hi)

theorem Linked.return_pc (h : Linked l u t ret) (sp : t.regs.rsp = l.childSP) :
    continuation t = ret := by
  unfold Linked at h
  change t.mem.readSize .q t.regs.rsp = _
  rw [h,sp,read_write_word]

theorem Linked.published (h : Linked l u t ret) (v : l.Valid) (target : l.target = .x86_64)
    (ok : selected decompressKey verifySignature d.wire = some r)
    (before : Resident d r u.mem.read) : Resident d r t.mem.read :=
  before.preserve v (OnAddNode.valid_length ok).2 (accepted_key ok)
    (fun a hit => h.outside v target a (fun overlap =>
      v.workspaceStack a (hit.workspace v) ((Layout.stack_partition v).2.1.2 a overlap)))

theorem Checkpoint.after_leaf (resume : Checkpoint d s u r i)
    (v : l.Valid) (target : l.target = .x86_64)
    (pc : t.rip = sitePC s.rip j) (live : t.ms = none)
    (sp : t.regs.rsp = l.childSP+8#64) (mem : Linked l u t ret)
    (work : t.regs.r15 = u.regs.r15) (req : t.regs.rbp = u.regs.rbp) (row : t.regs.r12 = u.regs.r12)
    (platform : NodeAdd.X86_64.platformState t = NodeAdd.X86_64.platformState u) :
    Checkpoint d s t r j := by
  have aligned : t.regs.rsp = l.saved.base := by
    have eq := Layout.savedSP l
    rw [target] at eq
    rw [sp,← eq]
    exact BitVec.sub_add_cancel _ _
  have equal : (reader t).Same (reader u) l.endpointBuffer.base 32 :=
    same_region (Layout.endpoint v).1 (fun a hit =>
      mem.outside v target a (fun overlap =>
        v.workspaceStack a ((Layout.endpoint_output v).2 a hit) ((Layout.stack_partition v).2.1.2 a overlap)))
  exact ⟨resume.ok,mem.published (d := d) v target resume.ok resume.resident,
    ⟨fun a out => (mem.outside v target a out.link).trans (resume.retained.cells a out)⟩,
    pc,live,aligned,equal.endpoint.trans resume.result,work.trans resume.work,req.trans resume.request,
    row.trans resume.lookup,(platform_of_node platform).trans resume.platform⟩

theorem equal_fixed (keep : Discv5.Requirements.ByteEqual.X86_64.StableMachineState u t) :
    NodeAdd.X86_64.platformState t = NodeAdd.X86_64.platformState u := by
  obtain ⟨_,df,xmm,mmx,mxcsr,fs,gs,bits⟩ := keep
  rw [NodeAdd.X86_64.platformState,NodeAdd.X86_64.platformState,df,xmm,mmx,mxcsr,fs,gs,bits]

end Discv5.NodesRecord.X86_64
