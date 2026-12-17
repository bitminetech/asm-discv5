import Proofs.Discv5NodesRecordARM64Port
import Proofs.Discv5NodesRecordResident
import Proofs.Discv5OnAddNodeARM64Snapshot
import ImportedProofs.Discv5NodesRecord.ARM64Endpoint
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

structure Checkpoint {l : Layout} (desc : Descriptor l) (s t : State)
    (r : ENRDecode.CheckedRecord) (i : Site) : Prop where
  ok : selected decompressKey verifySignature desc.wire = some r
  staging : StageBytes desc s t.mem
  resident : Resident desc r t.mem.read8
  retained : Retained l s t
  pc : t.pc = sitePC s.pc i
  live : t.status = .Running
  sp : t.sp = l.childSP
  result : (reader t).endpoint l.endpointBuffer.base = (endpointOf r).2
  work : t.readReg64 (.gpr 28) = l.workspace.base
  request : t.readReg64 (.gpr 20) = l.request.base
  lookup : t.readReg64 (.gpr 21) = l.lookup
  platform : NodeFind.ARM64.keptMachine t = NodeFind.ARM64.keptMachine s
  fixed : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)
  reads : Reads s.mem t.mem


variable {r : ENRDecode.CheckedRecord}

def gateTrace (l : Layout) (base : Address) (r : ENRDecode.CheckedRecord) :=
  if (endpointOf r).1 ≠ 0#64 then
    endpointBranchTrace base ++ portTrace base l.workspace.base
  else endpointBranchTrace base

def gateSite (r : ENRDecode.CheckedRecord) : Site :=
  if (endpointOf r).1 ≠ 0#64 then portTarget (endpointOf r).2.port else 112

def HasEndpoint (r : ENRDecode.CheckedRecord) : Prop :=
  (endpointOf r).1 ≠ 0#64 ∧ 1024 < (endpointOf r).2.port.toNat

theorem gate_site (r : ENRDecode.CheckedRecord) :
    gateSite r = 61 ∧ (endpointOf r).1 ≠ 0#64 ∧ 1024 < (endpointOf r).2.port.toNat ∨
    gateSite r = 112 ∧ ¬HasEndpoint r ∧ ∀ i, Bypass i r := by
  by_cases present : (endpointOf r).1 ≠ 0#64
  · rw [gateSite,if_pos present,portTarget]
    by_cases high : 1024 < (endpointOf r).2.port.toNat
    · exact .inl ⟨if_pos high,present,high⟩
    · exact .inr ⟨if_neg high,fun h => high h.2,fun _ => .port (Nat.le_of_not_gt high)⟩
  · rw [gateSite,if_neg present]
    exact .inr ⟨rfl,fun h => present h.1,fun _ => .endpoint (not_not.mp present)⟩

theorem EndpointResume.gate (resume : EndpointResume d s u r)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (grant : u.mem.canRead (l.workspace.base+13240#64) 8 = true) :
    ∃ t, Replay s.pc (continuation s) u (gateTrace l s.pc r) t ∧
      Checkpoint d s t r (gateSite r) ∧ t.mem = u.mem := by
  let a := endpointBranch s.pc u
  have cursor : Cursor s 55 u := ⟨resume.pc,resume.live,resume.retained.image h loan⟩
  obtain ⟨first,pc⟩ := endpoint_branch h.save cursor
  rw [resume.status] at pc
  have port : a.mem.read64 (l.workspace.base+13240#64) = (endpointOf r).2.port := by
    rw [← Layout.endpoint_base]
    exact congrArg ENREndpoint.Endpoint.port resume.result
  unfold gateTrace gateSite
  rw [endpointTarget] at pc
  by_cases present : (endpointOf r).1 ≠ 0#64
  · simp only [if_pos present] at pc ⊢
    obtain ⟨second,next⟩ := port_run h.save pc resume.work grant port
    let t := portState a s.pc l.workspace.base (endpointOf r).2.port
    exact ⟨t,first.append second,⟨resume.ok,resume.staging,resume.resident,⟨resume.retained.cells,resume.retained.perm⟩,next.pc,next.live,
      resume.sp,resume.result,resume.work,resume.request,resume.lookup,resume.platform,resume.fixed,resume.reads⟩,rfl⟩
  · simp only [if_neg present] at pc ⊢
    exact ⟨a,first,⟨resume.ok,resume.staging,resume.resident,⟨resume.retained.cells,resume.retained.perm⟩,pc.pc,pc.live,
      resume.sp,resume.result,resume.work,resume.request,resume.lookup,resume.platform,resume.fixed,resume.reads⟩,rfl⟩
end Discv5.NodesRecord.ARM64
