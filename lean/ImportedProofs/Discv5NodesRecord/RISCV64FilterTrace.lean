import ImportedProofs.Discv5NodesRecord.RISCV64ForwardTrace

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

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {u t : Machine} {r : ENRDecode.CheckedRecord} {q : Request}


variable {v y z : Machine} {w : WriteLoad d p base s} {w' : WriteLoad d p base t}
variable {g : AdmitLoad l p base s} {h : AdmitLoad l p base t}

theorem FilterRun.trace {ha hb : FilterHistory}
    (same : Comparison l p base s t q)
    (left : EndpointSite d p base s u r) (right : EndpointSite d p base t v r)
    (a : FilterRun r q g w u ha y) (b : FilterRun r q h w' v hb z) : ha = hb := by
  cases a with
  | port gateA _ ra =>
    cases b with
    | port gateB _ rb =>
      rw [PortVisit.trace left right gateA gateB]
    | distance gateB scanB _ rb => exact False.elim (ra rb.1)
    | localId gateB scanB checkB _ rb => exact False.elim (ra rb.1)
    | accepted gateB scanB checkB stepB _ fb endB rb => exact False.elim (ra ⟨fb.endpoint,fb.port⟩)
  | distance gateA scanA _ ra =>
    cases b with
    | port gateB _ rb => exact False.elim (rb ra.1)
    | distance gateB scanB _ rb =>
      rw [PortVisit.trace left right gateA gateB,
        DistanceVisit.trace same.valid same.initial same.other scanA scanB,
        ra.2.2,
        rb.2.2]
    | localId gateB scanB checkB _ rb => exact False.elim (Bool.false_ne_true (ra.2.1.symm.trans rb.2.1))
    | accepted gateB scanB checkB stepB _ fb endB rb => exact False.elim (Bool.false_ne_true (ra.2.1.symm.trans fb.distance))
  | localId gateA scanA checkA _ ra =>
    cases b with
    | port gateB _ rb => exact False.elim (rb ra.1)
    | distance gateB scanB _ rb => exact False.elim (Bool.false_ne_true (rb.2.1.symm.trans ra.2.1))
    | localId gateB scanB checkB _ rb =>
      rw [PortVisit.trace left right gateA gateB,
        DistanceVisit.trace same.valid same.initial same.other scanA scanB,
        ra.2.2.2,
        rb.2.2.2,
        SelfVisit.trace checkA checkB]
    | accepted gateB scanB checkB stepB _ fb endB rb => exact False.elim (fb.self (ra.2.2.1.trans same.local_id))
  | accepted gateA scanA checkA stepA _ fa endA ra =>
    cases b with
    | port gateB _ rb => exact False.elim (rb ⟨fa.endpoint,fa.port⟩)
    | distance gateB scanB _ rb => exact False.elim (Bool.false_ne_true (rb.2.1.symm.trans fa.distance))
    | localId gateB scanB checkB _ rb => exact False.elim (fa.self (rb.2.2.1.trans same.local_id.symm))
    | accepted gateB scanB checkB stepB _ fb endB rb =>
      rw [PortVisit.trace left right gateA gateB,
        DistanceVisit.trace same.valid same.initial same.other scanA scanB,
        ra,
        rb,
        SelfVisit.trace checkA checkB,
        ForwardRun.trace same (stepA.sp.trans stepB.sp.symm) fa fb endA endB]

end Discv5.NodesRecord.RISCV64
