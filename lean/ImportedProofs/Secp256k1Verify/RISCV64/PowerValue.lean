import Proofs.P256ModPow.RISCVResult

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (Addr BorrowAgreement)
open Crypto.P256.ModPow.RISCV64 (Invocation initialModulus initialBase initialExponent destination)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

theorem power_value {base : Addr} (c : Invocation base) :
    (readLimbs c.returned.mem (destination c.cpu).base).value =
      Crypto.P256.ModPow.referenceValue (initialModulus c.cpu) (initialBase c.cpu) (initialExponent c.cpu) := by
  have mBound : initialModulus c.cpu < 256 ^ 32 := (readLimbs _ _).value_lt
  have zBound : initialBase c.cpu < 256 ^ 32 := (readLimbs _ _).value_lt
  have eBound : initialExponent c.cpu < 256 ^ 32 := (readLimbs _ _).value_lt
  have resultBound : (readLimbs c.returned.mem (destination c.cpu).base).value < 256 ^ 32 := (readLimbs _ _).value_lt
  have powerBound : Crypto.P256.ModPow.referenceValue (initialModulus c.cpu)
      (initialBase c.cpu) (initialExponent c.cpu) < 256 ^ 32 :=
    (Nat.mod_lt _ c.operands.positive).trans mBound
  have bytes := congrArg ofLE (c.result_bytes (BorrowAgreement.refl _ _))
  change ofLE (toLE 32 (readLimbs c.returned.mem (destination c.cpu).base).value) =
    ofLE (Crypto.P256.ModPow.referenceBytes (toLE 32 (initialModulus c.cpu))
      (toLE 32 (initialBase c.cpu)) (toLE 32 (initialExponent c.cpu))) at bytes
  simpa only [Crypto.P256.ModPow.referenceBytes, ofLE_toLE,
    Nat.mod_eq_of_lt mBound, Nat.mod_eq_of_lt zBound, Nat.mod_eq_of_lt eBound,
    Nat.mod_eq_of_lt resultBound, Nat.mod_eq_of_lt powerBound] using bytes

end Discv5.Imported.Secp256k1Verify.RISCV64
