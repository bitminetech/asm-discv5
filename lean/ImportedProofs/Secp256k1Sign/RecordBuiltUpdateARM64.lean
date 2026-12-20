import ImportedProofs.Secp256k1Sign.RecordBodyUpdateARM64
import ImportedProofs.Secp256k1Sign.RecordProducedARM64
import ImportedProofs.Secp256k1Sign.RecordEnclosedARM64

namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
set_option maxRecDepth 46000
set_option maxHeartbeats 4000000
attribute [local irreducible] signature wire

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {m : Arm64.Memory} {sig : ByteArray}

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64 (Observation)
variable {s t u : State} {xs : List RLPHeader.ARM64.Access}
    {ys : List RLPBytes.ARM64.Access} {events : List Observation}

variable {v : State}

theorem Enclosed.local_write {o} (h : Enclosed l base state work x sk o s t v xs events) :
    LocalWrite work false s.mem v.mem :=
  (h.header.local_write h.small).trans (h.body.local_write h.small)

theorem Produced.local_write (h : Produced l base state work x sk m sig s t u v xs ys events) :
    LocalWrite work false s.mem v.mem := by
  have pc : t.pc = base + 0xdc := by rw [h.header.pc,h.header.start,BitVec.add_assoc];rfl
  obtain ⟨_,_,_,mem,_⟩ := signature_args l pc
  have step := h.sealedRun.called.local_write
  rw [signatureCall,mem] at step
  exact (h.header.local_write h.sealedRun.fits).trans (step.trans (h.copy.local_write h.sealedRun.fits))

end Discv5.RecordBuild.ARM64
