import ImportedProofs.Secp256k1Verify.RISCV64.PublicS
import ImportedProofs.Secp256k1Verify.RISCV64.PrepareStage
import ImportedProofs.Secp256k1Verify.RISCV64.DecisionPath

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_zero)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath)
open Crypto.X25519.Invert.RISCV64 (observations observations_append execute projectAll public_fragment copyPrefix)
open Secp256k1LiftX.RISCV64 (fragment_trace)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem hash_trace_public {a b : CPU} (flow : PublicFlow [0, 2, 18, 25] a b) :
    hashTrace a = hashTrace b := by
  let ops := ((storeScalar 576#64 ++ loadWords 18 0) ++ reduceOrder) ++ storeScalar 608#64
  have same : observations ops a = observations ops b := fragment_trace flow (by decide +kernel)
  simpa only [ops, observations_append, List.append_assoc, hashTrace, hashPrefixTrace,
    hashSuffixTrace, reducedHash, loadedHash, storedS, execute, List.foldl_append,
    Crypto.P256.ModPow.RISCV64.run] using same

private theorem address_public (off : Addr) {a b : CPU} (pc : a.pc = b.pc) :
    observations (globalAddress off) a = observations (globalAddress off) b :=
  fragment_trace (known := []) ⟨pc,fun _ hit => (List.not_mem_nil hit).elim⟩ (by rfl)

private theorem address_flow (off : Addr) {a b : CPU} (pc : a.pc = b.pc)
    (sp : a.reg 2 = b.reg 2) :
    PublicFlow [0,2,6] (execute (globalAddress off) a) (execute (globalAddress off) b) := by
  have l := global_address_effect a off
  have r := global_address_effect b off
  refine ⟨by rw [l.pc,r.pc,pc], ?_⟩
  intro n hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl | rfl
  · rw [reg_zero,reg_zero]
  · rw [l.saved 2 (by decide),r.saved 2 (by decide),sp]
  · rw [l.address,r.address,pc]

private theorem coordinates_public {a b : CPU} (pc : a.pc = b.pc) (sp : a.reg 2 = b.reg 2) :
    observations copyGeneratorCoordinates a = observations copyGeneratorCoordinates b ∧
      (execute copyGeneratorCoordinates a).pc = (execute copyGeneratorCoordinates b).pc ∧
      (execute copyGeneratorCoordinates a).reg 2 = (execute copyGeneratorCoordinates b).reg 2 := by
  rw [coordinates_copy_definition]
  have scan : ((projectAll (copyPrefix 6 2 0 0x60 4 2 8)).bind
      fun ops => publicPath ops [0,2,6]) = some [0,2,6] := by decide +kernel
  have both := public_fragment (address_flow 0x31a pc sp) scan
  rw [observations_append,observations_append,address_public _ pc,both.1]
  have exec (u : CPU) :
      execute (globalAddress 0x31a ++ copyPrefix 6 2 0 0x60 4 2 8) u =
        execute (copyPrefix 6 2 0 0x60 4 2 8) (execute (globalAddress 0x31a) u) := List.foldl_append
  rw [exec,exec]
  exact ⟨rfl,both.2.pc,both.2.regs 2 (by decide)⟩

private theorem height_public {a b : CPU} (pc : a.pc = b.pc) (sp : a.reg 2 = b.reg 2) :
    observations copyGeneratorHeight a = observations copyGeneratorHeight b := by
  rw [height_copy_definition,observations_append,observations_append,address_public _ pc]
  rw [fragment_trace (address_flow 0x212 pc sp) (by decide +kernel)]

theorem prepare_trace_public {a b : CPU} (flow : PublicFlow [0, 2, 25] a b) :
    observations prepareData a = observations prepareData b := by
  let opening := initializeScalarOne ++ copyRadixSquare
  have scan : ((projectAll opening).bind fun ops => publicPath ops [0,2,25]) = some [0,2,25] := by
    decide +kernel
  have shared := public_fragment flow scan
  have coordinates := coordinates_public shared.2.pc (shared.2.regs 2 (by decide))
  have exec (u : CPU) : execute (opening ++ copyGeneratorCoordinates) u =
      execute copyGeneratorCoordinates (execute opening u) := List.foldl_append
  change observations ((opening ++ copyGeneratorCoordinates) ++ copyGeneratorHeight) a =
    observations ((opening ++ copyGeneratorCoordinates) ++ copyGeneratorHeight) b
  simp only [observations_append,exec]
  rw [height_public coordinates.2.1 coordinates.2.2,shared.1,coordinates.1]

theorem decision_trace_public {a b : CPU} (flow : PublicFlow [0, 2, 25] a b) :
    decisionTrace a = decisionTrace b := by
  unfold decisionTrace
  rw [← List.append_assoc]
  exact terminal_trace (code := (loadAffineX ++ reduceOrder) ++ comparePoint)
    (last := setResult) (width := 4) flow (by decide +kernel) (fun _ => rfl)

end Discv5.Imported.Secp256k1Verify.RISCV64
