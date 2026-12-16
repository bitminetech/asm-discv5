import Proofs.Discv5NodesRecordRISCV64Port
import Proofs.Discv5NodesRecordResident
import Proofs.Discv5OnAddNodeRISCV64Snapshot
import ImportedProofs.Discv5NodesRecord.RISCV64Endpoint
import Proofs.Discv5NodesRecordRISCV64Return
import Proofs.Discv5NodesRecordRISCV64Endpoint
import Proofs.Discv5OnAddNodeStable

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.OnAddNode.RISCV64 (atBase)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.NodeAdd.RISCV64 (Kept branchState)

set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s u : Machine}

open Discv5.OnAddNode (RecordAt Published selected)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

structure Checkpoint {l : Layout} (desc : Descriptor l) (p : Placement) (base : Address) (s t : Machine)
    (r : ENRDecode.CheckedRecord) (i : SiteIndex) : Prop where
  ok : selected decompressKey verifySignature desc.wire = some r
  resident : Resident desc r (view p t).byteAt
  retained : Retained l p base s t
  pc : t.regs.get? .PC = some (sitePC base i)
  live : Live p s t
  sp : t.regs.get? .x2 = some l.childSP
  result : (reader p t).endpoint l.endpointBuffer.base = (endpointOf r).2
  work : t.regs.get? .x26 = some l.workspace.base
  request : t.regs.get? .x18 = some l.request.base
  lookup : t.regs.get? .x19 = some l.lookup
  spareReady : Available t


variable {r : ENRDecode.CheckedRecord}

def gateTrace (l : Layout) (base : Address) (r : ENRDecode.CheckedRecord) :=
  if (endpointOf r).1 ≠ 0#64 then
    endpointBranchTrace base ++ portTrace base l.workspace.base
  else endpointBranchTrace base

def gateSite (r : ENRDecode.CheckedRecord) : SiteIndex :=
  if (endpointOf r).1 ≠ 0#64 then portTarget (endpointOf r).2.port else 133

def HasEndpoint (r : ENRDecode.CheckedRecord) : Prop :=
  (endpointOf r).1 ≠ 0#64 ∧ 1024 < (endpointOf r).2.port.toNat

theorem gate_site (r : ENRDecode.CheckedRecord) :
    gateSite r = 75 ∧ (endpointOf r).1 ≠ 0#64 ∧ 1024 < (endpointOf r).2.port.toNat ∨
    gateSite r = 133 ∧ ¬HasEndpoint r ∧ ∀ i, Bypass i r := by
  by_cases present : (endpointOf r).1 ≠ 0#64
  · rw [gateSite,if_pos present,portTarget]
    by_cases high : 1024 < (endpointOf r).2.port.toNat
    · exact .inl ⟨if_pos high,present,high⟩
    · exact .inr ⟨if_neg high,fun h => high h.2,fun _ => .port (Nat.le_of_not_gt high)⟩
  · rw [gateSite,if_neg present]
    exact .inr ⟨rfl,fun h => present h.1,fun _ => .endpoint (not_not.mp present)⟩

theorem EndpointResume.gate (resume : EndpointResume d p base s u r)
    (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s)
    (grant : ∀ t, Kept u t → t.mem = u.mem → WordRead p t ((l.workspace.base+13240#64)+0#64)) :
    ∃ t, BodyReplay base (link s) u (gateTrace l base r) t ∧
      Checkpoint d p base s t r (gateSite r) ∧ t.mem = u.mem := by
  let a := endpointBranch base (endpointOf r).1 u
  have ready (t : Machine) (kept : Kept u t) (mem : t.mem = u.mem) : Ready p t base (link s) :=
    h.ready (after_local resume.live kept mem) (image_same (resume.retained.image h loan) mem)
  obtain ⟨first,ka,pc⟩ := endpoint_branch ready resume.pc resume.status
  have work : a.regs.get? .x26 = some l.workspace.base := by
    unfold a endpointBranch branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),resume.work]
  have port : mappedBytes (view p a) ((l.workspace.base+13240#64)+0#64) 8 = (endpointOf r).2.port := by
    rw [BitVec.add_zero,← Layout.endpoint_base]
    exact congrArg ENREndpoint.Endpoint.port resume.result
  have avail : Available a := by
    apply resume.spareReady.of_eq
    unfold spare a endpointBranch branchState
    repeat rw [read_put_other _ _ _ _ (by decide)]
  unfold gateTrace gateSite
  rw [endpointTarget] at pc
  by_cases present : (endpointOf r).1 ≠ 0#64
  · simp only [if_pos present] at pc ⊢
    obtain ⟨second,kb,next⟩ := port_run (fun w k eq => ready w (ka.trans k) eq)
      pc work (fun w k eq => grant w (ka.trans k) eq) port
    let t := portState a base l.workspace.base (endpointOf r).2.port
    have readyT : Available t := by
      apply avail.of_eq
      unfold spare t portState
      dsimp only
      unfold branchState
      repeat rw [read_put_other _ _ _ _ (by decide)]
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    refine ⟨t,first.append second,⟨resume.ok,resume.resident,⟨resume.retained.cells⟩,
      next,after_local resume.live (ka.trans kb) rfl,?_,resume.result,?_,?_,?_,readyT⟩,rfl⟩
    all_goals
      unfold t portState
      dsimp only
      rw [branchState,read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      unfold a endpointBranch branchState
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    · exact resume.sp
    · exact resume.work
    · exact resume.request
    · exact resume.lookup
  · simp only [if_neg present] at pc ⊢
    refine ⟨a,first,⟨resume.ok,resume.resident,⟨resume.retained.cells⟩,pc,
      after_local resume.live ka rfl,?_,resume.result,work,?_,?_,avail⟩,rfl⟩
    all_goals
      unfold a endpointBranch branchState
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
    · exact resume.sp
    · exact resume.request
    · exact resume.lookup
end Discv5.NodesRecord.RISCV64
