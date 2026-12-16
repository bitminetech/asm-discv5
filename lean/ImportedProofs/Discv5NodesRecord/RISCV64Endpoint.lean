import Proofs.Discv5NodesRecordRISCV64EndpointLoad
import Proofs.Discv5NodesRecordResident
import Proofs.Discv5OnAddNodeRISCV64Snapshot
import ImportedProofs.Discv5NodesRecord.RISCV64Pass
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

structure EndpointResume {l : Layout} (desc : Descriptor l) (p : Placement) (base : Address) (s t : Machine)
    (r : ENRDecode.CheckedRecord) : Prop where
  ok : selected decompressKey verifySignature desc.wire = some r
  resident : Resident desc r (view p t).byteAt
  retained : Retained l p base s t
  pc : t.regs.get? .PC = some (sitePC base 68)
  live : Live p s t
  sp : t.regs.get? .x2 = some l.childSP
  status : t.regs.get? .x10 = some (endpointOf r).1
  result : (reader p t).endpoint l.endpointBuffer.base = (endpointOf r).2
  work : t.regs.get? .x26 = some l.workspace.base
  request : t.regs.get? .x18 = some l.request.base
  lookup : t.regs.get? .x19 = some l.lookup
  spareReady : Available t

theorem EndpointSite.run (proof : Equal ENREndpoint.RISCV64.requirements)
    {r : ENRDecode.CheckedRecord} (site : EndpointSite d p base s u r) (v : l.Valid)
    (normal : ∀ a, l.endpointBuffer.Contains a → p.ordinary (p.physical a))
    (distinct : ∀ a b, ResidentByte l a → l.endpointBuffer.Contains b →
      p.physical b = p.physical a → False)
    (apart : ∀ a b, FixedByte l a → l.endpointBuffer.Contains b → p.physical b ≠ p.physical a)
    (h : HeaderEntry l p s base) (load : EndpointLoad l p s base) :
    ENREndpoint.RISCV64.Entry (endpointPlacement p u) u ∧
    ∃ t events, ENREndpoint.RISCV64.Completed u t events ∧ events.length ≤ 32 ∧
      Unchanged l (reader p t) (reader p u) ∧ EndpointResume d p base s t r ∧
      ∀ a, ¬ENREndpoint.RISCV64.Owned (endpointPlacement p u) l.endpointBuffer.base a →
        t.mem[a.toNat]? = u.mem[a.toNat]? := by
  have entry : ENREndpoint.RISCV64.Entry (endpointPlacement p u) u :=
    endpoint_access v h load site.retained site.live site.pc site.ret
      site.sp site.src site.dst site.full
  refine ⟨entry,?_⟩
  have before : Resident d r (view p u).byteAt := ⟨site.raw,site.pub⟩
  have src : ENREndpoint.RISCV64.source u = l.output.base := by
    simp [ENREndpoint.RISCV64.source,site.src]
  have dst : ENREndpoint.RISCV64.destination u = l.endpointBuffer.base := by
    simp [ENREndpoint.RISCV64.destination,site.dst]
  obtain ⟨t,events,done,steps,kept,live,status,result,frame⟩ :=
    endpoint_run (l := l) proof src dst site.pub normal entry
  have pc : t.regs.get? .PC = some (sitePC base 68) := by
    simpa [ENREndpoint.RISCV64.link,site.ret] using done.2
  have retained : Retained l p base s t := by
    constructor
    intro a outside
    refine (frame a ?_).trans (site.retained.cells a outside)
    rintro ⟨b,hit,eq⟩
    exact (outside b eq.symm).work ((Layout.endpoint_output v).2 b hit)
  have unchanged : Unchanged l (reader p t) (reader p u) := by
    intro a hit
    have fixed : FixedByte l a := hit
    apply congrArg (fun o : Option (BitVec 8) => o.getD 0) (frame (p.physical a) _)
    rintro ⟨b,inside,eq⟩
    exact apart a b fixed inside eq
  have eq : spare t = spare u := by
    unfold spare
    rw [kept.registers .x8 rfl,
      kept.registers .x9 rfl,
      kept.registers .x21 rfl,
      kept.registers .x22 rfl,
      kept.registers .x23 rfl,
      kept.registers .x24 rfl,
      kept.registers .x25 rfl,
      kept.registers .x27 rfl]
  refine ⟨t,events,done,steps,unchanged,⟨site.ok,?_,retained,pc,⟨site.live.1.trans live.1,site.live.2.trans live.2⟩,
    (kept.registers .x2 rfl).trans site.sp,status,result,
    (kept.registers .x26 rfl).trans site.work,(kept.registers .x18 rfl).trans site.request,
    (kept.registers .x19 rfl).trans site.lookup,site.spareReady.of_eq eq⟩,frame⟩
  apply before.preserve v (OnAddNode.valid_length site.ok).2 (accepted_key site.ok)
  intro a hit
  apply congrArg (fun o : Option (BitVec 8) => o.getD 0) (frame (p.physical a) _)
  rintro ⟨b,inside,addressEq⟩
  exact distinct a b hit inside addressEq

end Discv5.NodesRecord.RISCV64
