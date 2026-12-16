import Proofs.Discv5NodesRecordX86_64Port
import Proofs.Discv5NodesRecordResident
import Proofs.Discv5OnAddNodeX86_64Snapshot
import ImportedProofs.Discv5NodesRecord.X86_64Endpoint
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

structure Checkpoint {l : Layout} (desc : Descriptor l) (s t : Cpu)
    (r : ENRDecode.CheckedRecord) (i : Site) : Prop where
  ok : selected decompressKey verifySignature desc.wire = some r
  resident : Resident desc r t.mem.read
  retained : Retained desc s t
  pc : t.rip = sitePC s.rip i
  live : t.ms = none
  sp : t.regs.rsp = l.saved.base
  result : (reader t).endpoint l.endpointBuffer.base = (endpointOf r).2
  work : t.regs.r15 = l.workspace.base
  request : t.regs.rbp = l.request.base
  lookup : t.regs.r12 = l.lookup
  platform : Crypto.X86_64.platformState t = Crypto.X86_64.platformState s


variable {r : ENRDecode.CheckedRecord}

def gateTrace (l : Layout) (base : Address) (r : ENRDecode.CheckedRecord) :=
  if (endpointOf r).1 ≠ 0#64 then
    endpointBranchTrace base ++ portTrace base l.workspace.base
  else endpointBranchTrace base

def gateSite (r : ENRDecode.CheckedRecord) : Site :=
  if (endpointOf r).1 ≠ 0#64 then portTarget (endpointOf r).2.port else 96

def HasEndpoint (r : ENRDecode.CheckedRecord) : Prop :=
  (endpointOf r).1 ≠ 0#64 ∧ 1024 < (endpointOf r).2.port.toNat

theorem gate_site (r : ENRDecode.CheckedRecord) :
    gateSite r = 49 ∧ (endpointOf r).1 ≠ 0#64 ∧ 1024 < (endpointOf r).2.port.toNat ∨
    gateSite r = 96 ∧ ¬HasEndpoint r ∧ ∀ i, Bypass i r := by
  by_cases present : (endpointOf r).1 ≠ 0#64
  · rw [gateSite,if_pos present,portTarget]
    by_cases high : 1024 < (endpointOf r).2.port.toNat
    · exact .inl ⟨if_pos high,present,high⟩
    · exact .inr ⟨if_neg high,fun h => high h.2,fun _ => .port (Nat.le_of_not_gt high)⟩
  · rw [gateSite,if_neg present]
    exact .inr ⟨rfl,fun h => present h.1,fun _ => .endpoint (not_not.mp present)⟩

theorem EndpointResume.gate (resume : EndpointResume d s u r)
    (h : HeaderEntry l s) (loan : ReturnLoad l s)
    (canonicalExit : canonical (sitePC s.rip 96) = true) :
    ∃ t, Replay s.rip (continuation s) u (gateTrace l s.rip r) t ∧
      Checkpoint d s t r (gateSite r) ∧ t.mem = u.mem := by
  let a := endpointBranch s.rip u
  have cursor : Cursor s 45 u := ⟨resume.pc,resume.live,resume.retained.image h loan⟩
  obtain ⟨first,pc⟩ := endpoint_branch h.save cursor canonicalExit
  rw [resume.status] at pc
  have port : a.mem.readSize .q (l.workspace.base+13240#64) = (endpointOf r).2.port := by
    rw [← Layout.endpoint_base]
    exact congrArg ENREndpoint.Endpoint.port resume.result
  unfold gateTrace gateSite
  rw [endpointTarget] at pc
  by_cases present : (endpointOf r).1 ≠ 0#64
  · simp only [if_pos present] at pc ⊢
    obtain ⟨second,next⟩ := port_run h.save pc resume.work port canonicalExit
    let t := portState a s.rip (endpointOf r).2.port
    exact ⟨t,first.append second,⟨resume.ok,resume.resident,⟨resume.retained.cells⟩,next.pc,next.live,
      resume.sp,resume.result,resume.work,resume.request,resume.lookup,resume.platform⟩,rfl⟩
  · simp only [if_neg present] at pc ⊢
    exact ⟨a,first,⟨resume.ok,resume.resident,⟨resume.retained.cells⟩,pc.pc,pc.live,
      resume.sp,resume.result,resume.work,resume.request,resume.lookup,resume.platform⟩,rfl⟩
end Discv5.NodesRecord.X86_64
