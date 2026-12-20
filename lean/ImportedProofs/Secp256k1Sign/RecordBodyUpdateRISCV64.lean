import ImportedProofs.Secp256k1Sign.RecordLoopUpdateRISCV64
import ImportedProofs.Secp256k1Sign.RecordSealedRISCV64
import ImportedProofs.Secp256k1Sign.RecordListRunRISCV64

namespace Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
set_option maxRecDepth 38000
set_option maxHeartbeats 2500000

variable {state work base : Address} {l : LinkLayout} {x : Input}
    {kind : Envelope} {sig sig' : Bytes}

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement link pointer sourcePointer count output)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState applyHistory projectedCPU projected_reg NativeEffects)

variable {s t s' t' : CPU} {events events' : List Copy.RISCV64.Access} {p : Placement}
    {m u m' u' : RegisterMachine} {layout : TranslatedMemory}
    {plan plan' : Policy layout p} {tick tick' : Nat}

variable {xs : List RLPHeader.RISCV64.Access}

theorem ListRun.local_write (h : ListRun layout p l state work kind x s m plan tick u t xs)
    (fit : (payload x).length ≤ 233) : LocalWrite work false s.mem t.mem := by
  have bound := (kind.bounds fit).2.2.2
  rw [h.written.effect,Envelope.dest]
  exact RecordBuild.local_write _ _ _ _ _ (by omega)

theorem AppendRun.local_write (h : AppendRun layout p l state work kind x sig s m plan tick u t events)
    (fit : (payload x).length ≤ 233) : LocalWrite work false s.mem t.mem := by
  have bound := (kind.body_bounds fit).2
  rw [h.memory,Envelope.cursor]
  exact RecordBuild.local_write _ _ _ _ _ (by omega)

theorem Seal.local_write {bs : ByteArray} {trace : List RLPBytes.RISCV64.Access}
    (h : Seal layout p base state work x bs s m plan tick u t trace) :
    LocalWrite work false s.mem t.mem := by
  have bound := (Envelope.record.bounds h.pos.ready.fits).2.2.1
  have size := h.pos.ready.size
  rw [h.memory,sig_start,sigOff]
  exact RecordBuild.local_write _ _ _ _ _ (by omega)

end Discv5.RecordBuild.RISCV64
