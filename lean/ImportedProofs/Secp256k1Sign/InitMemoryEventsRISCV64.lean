import ImportedProofs.Secp256k1Sign.InitEventsRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary wrapperObservations scalarTrace scalar_observations)
open Discv5.Reseed.RISCV64 (fetchGranules)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxHeartbeats 6500000
set_option maxRecDepth 46000

def requirements (s t : CPU) : Block → Prop
  | .args .stage | .exit => s.reg 2 = t.reg 2
  | .args .identity => s.reg 9 = t.reg 9 ∧ s.reg 18 = t.reg 18
  | _ => True

theorem scalar_public (r : Block) {s t : CPU} (pc : s.pc = t.pc)
    (same : requirements s t r) :
    scalarTrace s (localOps r) = scalarTrace t (localOps r) := by
  cases r <;> try rename_i e; cases e
  all_goals
    simp (config := {decide := true}) [requirements,CPU.reg] at same
    simp_all (config := {decide := true}) [scalarTrace,localOps,prepare,saves,savedRegs,
      arguments,keyArgs,copyArgs,decompressArgs,hashArgs,timers,identityArgs,publicArgs,
      endpointArgs,buildArgs,publishArgs,clearArgs,keyTest,status,ok,exitOps,
      Instruction.step,Op.accesses,CPU.advance,CPU.put,CPU.reg,CPU.write]

end Discv5.Init.RISCV64
