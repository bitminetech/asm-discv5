import Proofs.Discv5NodesRecordRISCV64Outer
import Proofs.Discv5NodesRecordRISCV64Endpoint

namespace Discv5.NodesRecord.RISCV64

open LeanRV64D Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.NodeAdd.RISCV64 (endpointPlacement endpoint_kept)
open Discv5.ENREndpoint.RISCV64 (destination readEndpoint Owned)
open Discv5.OnAddNode (Published fields)
open Discv5.OnAddNode.RISCV64 (atBase field_view)

structure EndpointMap (l : Layout) (p : Placement) (s : Machine) (addr : Discv5.Baseline.Address) (resumePC : Discv5.Baseline.Address) : Prop where
  image : ∀ i < ENREndpoint.RISCV64.imageBytes.length,
      (view p s).byteAt (childPC base .endpoint + BitVec.ofNat 64 i) = ENREndpoint.RISCV64.imageBytes[i]!
  valid : (ENREndpoint.RISCV64.code addr).Valid
  aligned : addr.toNat % 4 = 0
  exec : p.executable resumePC
  outside : ¬(ENREndpoint.RISCV64.code addr).Contains resumePC
  even : Sail.BitVec.access resumePC 0 = 0#1
  ram : ENREndpoint.RISCV64.LinuxBoundary (endpointPlacement p s) addr
      l.output.base l.endpointBuffer.base s

structure EndpointLoad (l : Layout) (p : Placement) (initial : Machine) (base : Discv5.Baseline.Address) : Prop where
  mapped : ∀ s : Machine, Live p initial s →
    Outer l p initial s →
    EndpointMap l p s (NodesRecord.RISCV64.childPC base .endpoint) (sitePC base 68)

theorem endpoint_access {l : Layout} {p : Placement} {base : Discv5.Baseline.Address}
    {initial s : Machine} (v : l.Valid) (h : HeaderEntry l p initial base)
    (load : EndpointLoad l p initial base) (keep : Retained l p base initial s)
    (live : Live p initial s)
    (here : s.regs.get? .PC = some (NodesRecord.RISCV64.childPC base .endpoint))
    (lr : s.regs.get? .x1 = some (sitePC base 68))
    (sp : s.regs.get? .x2 = some l.childSP)
    (src : s.regs.get? .x10 = some l.output.base)
    (dst : s.regs.get? .x11 = some l.endpointBuffer.base)
    (full : ∃ rf, ENREndpoint.RISCV64.agrees s rf) :
    ENREndpoint.RISCV64.Entry (endpointPlacement p s) s := by
  have codeMap := load.mapped s live (keep.external h)
  exact endpoint_entry v h.target here sp
    lr src dst full
    codeMap.image codeMap.valid codeMap.aligned codeMap.exec
    codeMap.outside codeMap.even codeMap.ram

end Discv5.NodesRecord.RISCV64
