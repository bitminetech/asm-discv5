import ImportedProofs.Secp256k1Sign.RecordFinishRISCV64
import ImportedProofs.Secp256k1Sign.RecordWritten
import ImportedProofs.Secp256k1Sign.RecordBuiltUpdateRISCV64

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

theorem Produced.final_update {out trace last} (h : Produced layout p l state work x sk m sig initial entered plan tick s start v f xs ys events)
    (publishedRun : Publication layout p l state work x sig plan now v n out last trace) :
    RecordWrite state work false s.mem out.mem := by
  refine (h.local_write.record state).trans ?_
  cases publishedRun with
  | reject =>
    cases h with
    | run _ _ _ _ _ _ ready candidate cursor pc top ptr =>
      have endPtr : v.reg 10 = v.reg 2 + 1920 + BitVec.ofNat 64 (wire x sig).length := by
        rw [cursor,← top,BitVec.add_assoc (v.reg 2)];rfl
      rw [(final_guard candidate ready.caller pc endPtr).2.1]
      exact Update.refl _ _
  | @release _ _ _ _ _ _ z _ small _ _ _ _ _ _ _ _ _ _ _ mem eq =>
    have success : (execute successOps z).mem = z.mem := rfl
    rw [eq,success,mem]
    exact record_write _ _ _ _ small

end Discv5.RecordBuild.RISCV64
