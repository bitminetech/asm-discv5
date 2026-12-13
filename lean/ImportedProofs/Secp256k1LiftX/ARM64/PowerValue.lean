import ImportedProofs.Secp256k1LiftX.ARM64.PowerStage
import ImportedProofs.Secp256k1LiftX.Arithmetic

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (SameCellsOn)
open Crypto.P256.ModPow (encodeMont referenceValue referenceBytes)
open Crypto.P256.ModPow.ARM64
  (Invocation scopeAt modulusValue originalBase exponentInput)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (toLE ofLE ofLE_toLE)

attribute [local irreducible] Invocation.returned

theorem power_value {base : Word} (power : Invocation (powAddress base)) {out : State}
    (same : SameCellsOn (scopeAt (powAddress base) power.cpu).protected power.returned.mem out.mem) :
    (readLimbs out.mem (power.cpu.readReg64 .x0)).value =
      referenceValue (modulusValue power.cpu) (originalBase power.cpu) (exponentInput power.cpu) := by
  have bytes := power.result_bytes same
  unfold Invocation.expected referenceBytes at bytes
  have m := (readLimbs power.cpu.mem (power.cpu.readReg64 .x3)).value_lt
  have x := (Crypto.P256.ModPow.ARM64.baseInput power.cpu).value_lt
  have e := (readLimbs power.cpu.mem (power.cpu.readReg64 .x2)).value_lt
  change modulusValue power.cpu < 256 ^ 32 at m
  change originalBase power.cpu < 256 ^ 32 at x
  change exponentInput power.cpu < 256 ^ 32 at e
  rw [ofLE_toLE, ofLE_toLE, ofLE_toLE, Nat.mod_eq_of_lt m, Nat.mod_eq_of_lt x, Nat.mod_eq_of_lt e] at bytes
  have result := congrArg ofLE bytes
  have outBound := (readLimbs out.mem (power.cpu.readReg64 .x0)).value_lt
  change (readLimbs out.mem (power.cpu.readReg64 .x0)).value < 256 ^ 32 at outBound
  have resultBound : referenceValue (modulusValue power.cpu) (originalBase power.cpu)
      (exponentInput power.cpu) < 256 ^ 32 := by
    unfold referenceValue encodeMont
    exact (Nat.mod_lt _ power.modulo.1).trans m
  rwa [ofLE_toLE, ofLE_toLE, Nat.mod_eq_of_lt outBound, Nat.mod_eq_of_lt resultBound] at result

theorem power_keeps_wrapper_registers {base : Word} (power : Invocation (powAddress base)) :
    power.returned.readReg64 .x19 = power.cpu.readReg64 .x19 ∧
    power.returned.readReg64 .x21 = power.cpu.readReg64 .x21 ∧
    power.returned.readReg64 .x28 = power.cpu.readReg64 .x28 := by
  exact ⟨power.restore_register ⟨2, by decide⟩, power.restore_register ⟨4, by decide⟩,
    power.restore_register ⟨11, by decide⟩⟩

theorem power_candidate {base : Word} (power : Invocation (powAddress base)) {out : State}
    (same : SameCellsOn (scopeAt (powAddress base) power.cpu).protected power.returned.mem out.mem)
    (x : Nat) (modulus : modulusValue power.cpu = prime)
    (input : originalBase power.cpu = encodeMont prime (rhs x))
    (exponent : exponentInput power.cpu = sqrtExponent) :
    (readLimbs out.mem (power.cpu.readReg64 .x0)).value =
      encodeMont prime (rootCandidate x) := by
  rw [power_value power same, modulus, input, exponent, candidate_encoded]

end Discv5.Imported.Secp256k1LiftX.ARM64
