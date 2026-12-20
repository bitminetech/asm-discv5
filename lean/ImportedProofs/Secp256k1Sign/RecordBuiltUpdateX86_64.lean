import ImportedProofs.Secp256k1Sign.RecordBodyUpdateX86_64
import ImportedProofs.Secp256k1Sign.RecordProducedX86_64
import ImportedProofs.Secp256k1Sign.RecordEnclosedX86_64

namespace Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
set_option maxRecDepth 46000
set_option maxHeartbeats 4000000
attribute [local irreducible] signature wire

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {m : Arm64.Memory} {sig : ByteArray}

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Copy.X86_64 (Grants Observation)
variable {s t u : Cpu} {xs : List RLPHeader.X86_64.Access}
    {ys : List RLPBytes.X86_64.Access} {a : RLPHeader.X86_64.Authority}
    {b : RLPBytes.X86_64.Authority} {g : Grants}

variable {v : Cpu} {events : List Observation}

theorem Enclosed.local_write {o} (h : Enclosed a g l base state work x sk o s t v xs events) :
    LocalWrite work true (byteView s.mem) (byteView v.mem) :=
  (h.header.local_write h.small).trans (h.body.local_write h.small)

theorem Produced.local_write (h : Produced a b g l base state work x sk m sig s t u v xs ys events) :
    LocalWrite work true (byteView s.mem) (byteView v.mem) := by
  obtain ⟨_,_,mem,sp,_⟩ := signature_args h.header.done.restored.2.2.1
  refine (h.header.local_write h.sealedRun.fits).trans
    (Update.trans ?_ (h.sealedRun.called.local_write.trans (h.copy.local_write h.sealedRun.fits)))
  change LocalWrite _ _ _ (byteView ((execute signatureArgs t).mem.writeSize .q
    ((execute signatureArgs t).regs.rsp - 8#64) _))
  rw [mem,sp,h.header.stack]
  exact return_write _ _ _

end Discv5.RecordBuild.X86_64
