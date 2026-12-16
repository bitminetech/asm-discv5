import Proofs.Discv5NodesRecordFixed
import Proofs.Discv5OnAddNodeRISCV64Snapshot
import ImportedProofs.Discv5NodesRecord.RISCV64Reject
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
set_option maxHeartbeats 420000

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s u : Machine}

open Discv5.OnAddNode (RecordAt Published selected)

structure EndpointSite {l : Layout} (desc : Descriptor l) (p : Placement) (base : Address) (s t : Machine)
    (r : ENRDecode.CheckedRecord) : Prop where
  ok : selected decompressKey verifySignature desc.wire = some r
  raw : RecordAt (recordView l (view p t).byteAt) desc.wire
  pub : Published (atBase (view p t) l.output.base) r
  retained : Retained l p base s t
  pc : t.regs.get? .PC = some (childPC base .endpoint)
  ret : t.regs.get? .x1 = some (sitePC base 68)
  live : Live p s t
  sp : t.regs.get? .x2 = some l.childSP
  src : t.regs.get? .x10 = some l.output.base
  dst : t.regs.get? .x11 = some l.endpointBuffer.base
  work : t.regs.get? .x26 = some l.workspace.base
  request : t.regs.get? .x18 = some l.request.base
  lookup : t.regs.get? .x19 = some l.lookup
  spareReady : Available t
  full : ∃ regs, ENREndpoint.RISCV64.agrees t regs

private theorem endpoint_arguments (l : Layout) (base : Address) (s : Machine) :
    let t := sendEndpoint l base s
    t.regs.get? .PC = some (childPC base .endpoint) ∧
    t.regs.get? .x1 = some (sitePC base 68) ∧
    t.regs.get? .x10 = some l.output.base ∧ t.regs.get? .x11 = some l.endpointBuffer.base := by
  intro t
  refine ⟨read_put _ _ _,(read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),?_,?_⟩
  all_goals
    unfold t sendEndpoint called
    dsimp only
    repeat rw [read_put_other _ _ _ _ (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
  · exact advance_value _ _ _ _ (by decide)
  · rw [Layout.endpoint_base]; exact advance_value _ _ _ _ (by decide)

open Discv5.OnAddNode.RISCV64 (reader)

theorem DecodeResume.pass (resume : DecodeResume d p base s u) (v : l.Valid)
    (h : HeaderEntry l p s base) (loan : ReturnLoad l p base s)
    (aligned : Sail.BitVec.access (childPC base .endpoint) 0 = 0#1)
    (zero : u.regs.get? .x10 = some 0#64) :
    ∃ t r, BodyReplay base (link s) u (selectTrace base ++ endpointTrace base) t ∧
      DataSame l (reader p t) (reader p u) ∧ EndpointSite d p base s t r := by
  have keep := resume.retained v
  let a := selectedStatus base 0#64 u
  let t := sendEndpoint l base a
  obtain ⟨status,got,decoded⟩ := resume.result
  rw [zero] at got
  obtain rfl := Option.some.inj got.symm
  obtain ⟨r,ok,pub⟩ := decoded.admit rfl
  have ready (t : Machine) (kept : Kept u t) (mem : t.mem = u.mem) : Ready p t base (link s) :=
    h.ready (after_local resume.live kept mem) (image_same (keep.image h loan) mem)
  obtain ⟨path,ka,pc⟩ := select_run ready resume.pc zero
  have work : a.regs.get? .x26 = some l.workspace.base := by
    unfold a selectedStatus branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),resume.work]
  obtain ⟨call,kt⟩ := send_endpoint (fun w k eq => ready w (ka.trans k) eq) pc work aligned
  have live : Live p s t := after_local resume.live (ka.trans kt) rfl
  obtain ⟨entry,ret,src,dst⟩ := endpoint_arguments l base a
  have eq : spare t = spare u := by
    unfold spare t sendEndpoint called
    dsimp only
    repeat rw [read_put_other _ _ _ _ (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    unfold a selectedStatus branchState
    repeat rw [read_put_other _ _ _ _ (by decide)]
  obtain ⟨v12,v13,v14,x12,x13,x14⟩ := resume.temps
  have full : ∃ regs, ENREndpoint.RISCV64.agrees t regs := by
    let regs : ENREndpoint.RISCV64.Registers := fun g =>
      match g with
      | .zero => 0
      | .ra => sitePC base 68
      | .a2 => v12
      | .a3 => v13
      | .a4 => v14
      | .a0 => l.output.base
      | .a1 => l.endpointBuffer.base
    refine ⟨regs,?_⟩
    intro g
    cases g
    · rfl
    · exact ret
    case a0 => exact src
    case a1 => exact dst
    all_goals
      simp only [ENREndpoint.RISCV64.GPR.read,regs,t,sendEndpoint,called]
      repeat rw [read_put_other _ _ _ _ (by decide)]
      repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
      unfold a selectedStatus branchState
      rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
      assumption
  refine ⟨t,r,path.append call,fun _ _ => rfl,ok,resume.bytes,pub,⟨keep.cells⟩,entry,ret,live,
    ?_,src,dst,?_,?_,?_,resume.spareReady.of_eq eq,full⟩
  all_goals
    unfold t sendEndpoint called
    dsimp only
    repeat rw [read_put_other _ _ _ _ (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    unfold a selectedStatus branchState
    rw [read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide)]
  · exact resume.sp
  · exact resume.work
  · exact resume.request
  · exact resume.lookup

end Discv5.NodesRecord.RISCV64
