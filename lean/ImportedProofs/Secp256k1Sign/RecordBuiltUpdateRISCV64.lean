import ImportedProofs.Secp256k1Sign.RecordBodyUpdateRISCV64
import ImportedProofs.Secp256k1Sign.RecordProducedRISCV64
import ImportedProofs.Secp256k1Sign.RecordEnclosedRISCV64

namespace Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
set_option maxRecDepth 46000
set_option maxHeartbeats 4000000
attribute [local irreducible] signature wire

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {m : Arm64.Memory} {sig : ByteArray}

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.RLPBytes.RISCV64 (link textRegion)

variable {s t u : CPU} {a b c d n : RegisterMachine} {layout : TranslatedMemory} {p : Placement}
    {xs : List RLPHeader.RISCV64.Access} {ys : List RLPBytes.RISCV64.Access}
    {plan env : Policy layout p} {tick now : Nat}

open Discv5.Reseed.RISCV64 (applyHistory_system applyHistory_frame)
variable {initial v : CPU} {entered start f : RegisterMachine} {events : List Copy.RISCV64.Access}

theorem Enclosed.local_write {w trace} (h : Enclosed layout p l state work x sk initial entered plan tick s start a b t xs c w v trace) :
    LocalWrite work false s.mem v.mem :=
  (h.header.local_write h.small).trans (h.body.local_write h.small)

theorem Produced.local_write (h : Produced layout p l state work x sk m sig initial entered plan tick s start v f xs ys events) :
    LocalWrite work false s.mem v.mem := by
  cases h with
  | @run _ _ _ _ _ t u _ header _ encoded _ copy _ _ _ _ _ _ =>
    have basic_step (i : Instruction) (s : CPU) : (ordinary i).step s = i.step s := rfl
    have mem : (signatureCall l t).mem = t.mem := by
      simp (config := {decide := true}) [signatureCall,entryState,execute,signatureArgs,basic_step,
        Instruction.step,CPU.advance,CPU.put]
    have step := encoded.called.local_write
    rw [mem] at step
    exact (header.local_write encoded.fits).trans (step.trans (copy.local_write encoded.fits))

end Discv5.RecordBuild.RISCV64
