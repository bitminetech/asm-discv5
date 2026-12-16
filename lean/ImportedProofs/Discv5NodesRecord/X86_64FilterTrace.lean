import ImportedProofs.Discv5NodesRecord.X86_64ForwardTrace

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.X86_64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : Cpu} {mode : LinkLayout} {u t : Cpu} {r : ENRDecode.CheckedRecord} {q : Request}


variable {v y z : Cpu} {w : WriteLoad d s} {w' : WriteLoad d t}
variable {g : AdmitLoad l s} {h : AdmitLoad l t}

theorem FilterRun.trace {ha hb : FilterHistory}
    (same : Comparison l s t q)
    (left : EndpointSite d s u r) (right : EndpointSite d t v r)
    (a : FilterRun r q g w u ha y) (b : FilterRun r q h w' v hb z) : ha = hb := by
  cases a with
  | port gateA _ ra =>
    cases b with
    | port gateB _ rb =>
      rw [PortVisit.trace left right same.pc gateA gateB]
    | distance gateB scanB _ rb => exact False.elim (ra rb.1)
    | localId gateB scanB checkB _ rb => exact False.elim (ra rb.1)
    | accepted gateB scanB checkB stepB _ fb endB rb => exact False.elim (ra ⟨fb.endpoint,fb.port⟩)
  | distance gateA scanA _ ra =>
    cases b with
    | port gateB _ rb => exact False.elim (rb ra.1)
    | distance gateB scanB _ rb =>
      rw [PortVisit.trace left right same.pc gateA gateB,
        DistanceVisit.trace same.valid same.initial same.other same.pc scanA scanB,
        ra.2.2,
        rb.2.2]
    | localId gateB scanB checkB _ rb => exact False.elim (Bool.false_ne_true (ra.2.1.symm.trans rb.2.1))
    | accepted gateB scanB checkB stepB _ fb endB rb => exact False.elim (Bool.false_ne_true (ra.2.1.symm.trans fb.distance))
  | localId gateA scanA checkA _ ra =>
    cases b with
    | port gateB _ rb => exact False.elim (rb ra.1)
    | distance gateB scanB _ rb => exact False.elim (Bool.false_ne_true (rb.2.1.symm.trans ra.2.1))
    | localId gateB scanB checkB _ rb =>
      rw [PortVisit.trace left right same.pc gateA gateB,
        DistanceVisit.trace same.valid same.initial same.other same.pc scanA scanB,
        ra.2.2.2,
        rb.2.2.2,
        SelfVisit.trace same.pc checkA checkB]
    | accepted gateB scanB checkB stepB _ fb endB rb => exact False.elim (fb.self (ra.2.2.1.trans same.local_id))
  | accepted gateA scanA checkA stepA _ fa endA ra =>
    cases b with
    | port gateB _ rb => exact False.elim (rb ⟨fa.endpoint,fa.port⟩)
    | distance gateB scanB _ rb => exact False.elim (Bool.false_ne_true (rb.2.1.symm.trans fa.distance))
    | localId gateB scanB checkB _ rb => exact False.elim (fa.self (rb.2.2.1.trans same.local_id.symm))
    | accepted gateB scanB checkB stepB _ fb endB rb =>
      rw [PortVisit.trace left right same.pc gateA gateB,
        DistanceVisit.trace same.valid same.initial same.other same.pc scanA scanB,
        ra,
        rb,
        SelfVisit.trace same.pc checkA checkB,
        ForwardRun.trace same (stepA.sp.trans stepB.sp.symm) fa fb endA endB]

end Discv5.NodesRecord.X86_64
