import ImportedProofs.Secp256k1Sign.RecordLoopUpdateARM64
import ImportedProofs.Secp256k1Sign.RecordSealedARM64
import ImportedProofs.Secp256k1Sign.RecordListRunARM64

namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
set_option maxRecDepth 38000
set_option maxHeartbeats 2500000

variable {state work base : Address} {l : LinkLayout} {x : Input}
    {kind : Envelope} {sig sig' : Bytes}

open Arm64
open Discv5.Copy.ARM64 (size destination source continuation Observation)

variable {s t s' t' : State} {events events' : List Observation}

variable {xs : List RLPHeader.ARM64.Access}

theorem ListRun.local_write (h : ListRun l base state work kind x s t xs)
    (fit : (payload x).length ≤ 233) : LocalWrite work false s.mem t.mem := by
  have bound := (kind.bounds fit).2.2.2
  rw [h.written.effect,Envelope.dest]
  exact RecordBuild.local_write _ _ _ _ _ (by omega)

theorem AppendRun.local_write (h : AppendRun l base state work kind x sig s t events)
    (fit : (payload x).length ≤ 233) : LocalWrite work false s.mem t.mem := by
  have bound := (kind.body_bounds fit).2
  have prep := body_args l base kind s
  rw [h.transfer.writes,Copy.ARM64.destination,prep.pointer,h.cursor,prep.memory,Envelope.cursor]
  exact RecordBuild.local_write _ _ _ _ _ (by omega)

theorem Seal.local_write {bs : ByteArray} {trace : List RLPBytes.ARM64.Access}
    (h : Seal state work x bs s t trace) :
    LocalWrite work false s.mem t.mem := by
  have bound := (Envelope.record.bounds h.pos.ready.fits).2.2.1
  have size := h.pos.ready.size
  have ptr : (RLPBytes.ARM64.output s).base = sigStart work x := h.pos.cursor
  rw [h.done.memory,ptr,sig_start,sigOff]
  exact RecordBuild.local_write _ _ _ _ _ (by omega)

end Discv5.RecordBuild.ARM64
