import ImportedProofs.Discv5OnHandshake.X86_64RecordReturn
import ImportedProofs.Discv5OnAddNode.X86_64DecoderTrace

namespace Discv5.ENRDecode.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (fetch loaded)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC)
open Discv5.Imported.Secp256k1Verify.X86_64 (fullFamily)

set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

variable {base : Val} {layout : LinkLayout} {s t u v : Cpu} {a b : Authority}
  {xs ys : List Event} {n m : Nat}

/-- Reconcile the two concrete decoder returns with a single report of
their linked instruction and data accesses, including both crypto calls. -/
theorem Invocation.common_report {d : Deployment layout} {es fs : List Observation}
    (x y : Invocation d)
    (regs : x.cpu.regs = y.cpu.regs)
    (caller : x.caller = y.caller) (point : x.point = y.point) (verify : x.verify = y.verify)
    (offset : x.off = y.off) (wire : x.wire = y.wire)
    (room : 10240 ≤ d.scratch.bytes)
    (left : x.Completed es t) (right : y.Completed fs u) :
    ∃ log, es.length = log.length ∧ fs.length = log.length ∧
      x.Completed log t ∧ SerialResult d.scope x.cpu t x.wire log ∧
      y.Completed log u ∧ SerialResult d.scope y.cpu u y.wire log := by
  obtain ⟨log,p,q,one,sa,two,sb⟩ := Discv5.OnAddNode.X86_64.paired_decoder
    x y rfl regs caller point verify offset wire room
  obtain ⟨l,rfl⟩ := x.same_return x rfl left one
  obtain ⟨r,rfl⟩ := y.same_return y rfl right two
  exact ⟨log,l,r,one,sa,two,sb⟩

end Discv5.ENRDecode.X86_64
