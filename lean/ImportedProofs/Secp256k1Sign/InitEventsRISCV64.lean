import ImportedProofs.Secp256k1Sign.InitPositionsRISCV64
import ImportedProofs.Secp256k1Sign.RecordTraceRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary wrapperObservations scalarTrace scalar_observations)
open Discv5.Reseed.RISCV64 (fetchGranules)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxHeartbeats 6500000
set_option maxRecDepth 46000

def localOps : Block → List Instruction
  | .args .stage => prepare
  | .args .publicKey => keyArgs
  | .args .secret => copyArgs
  | .args .decompress => decompressArgs
  | .args .hash => hashArgs
  | .args .reseed => []
  | .args .identity => timers ++ identityArgs
  | .args .publicEntry => publicArgs
  | .args .endpoint => endpointArgs
  | .args .build => buildArgs
  | .args .publish => publishArgs
  | .args .clear => clearArgs
  | .call _ => []
  | .checkKey => keyTest
  | .checkBuild => [status]
  | .rejectKey => []
  | .ok => [ok]
  | .exit => exitOps

def standard : Block → Bool
  | .args .reseed | .args .clear | .call _ => false
  | _ => true

theorem standard_ops (l : LinkLayout) (a b : Bool) (r : Block) (ok : standard r) :
    (block l a b r).map (fun i => aesInstruction (i.encoding.width,i.instr)) =
      (localOps r).map (some ∘ ordinary) ∧
    (block l a b r).map (·.encoding.width) = (localOps r).map (·.bytes) := by
  cases r with
  | args e => cases e <;> cases l <;> first | contradiction | exact ⟨rfl,rfl⟩
  | call => contradiction
  | _ => cases l <;> exact ⟨rfl,rfl⟩

theorem local_events (l : LinkLayout) (a b : Bool) (r : Block) (s : CPU)
    (localOnly : r.edge = none) (notLimits : r ≠ .args .reseed) :
    wrapperObservations s (block l a b r) = scalarTrace s (localOps r) := by
  by_cases isClear : r = .args .clear
  · subst r
    cases l <;> rfl
  have valid : standard r := by
    cases r with
    | args e => cases e <;> first | rfl | contradiction
    | call => contradiction
    | _ => rfl
  obtain ⟨ops,widths⟩ := standard_ops l a b r valid
  exact scalar_observations s ops widths

end Discv5.Init.RISCV64
