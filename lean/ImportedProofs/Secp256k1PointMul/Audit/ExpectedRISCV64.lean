import ImportedProofs.Secp256k1PointMul.RISCV64.Equal

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.SailPort (RegisterMachine)
open Discv5.Imported.Secp256k1PointMul.RISCV64

example : Stateless.Equal RISCV64.crypto_secp256k1_point_mul.requirements :=
  RISCV64.crypto_secp256k1_point_mul.equal

example : privateBytes = 992 := rfl
example : instructionCount = 2921826 := by decide +kernel

example {base : BitVec 64} (call : NativeCall base) (env : Environment call) :
    ∃ (events : List (List Access)) (out : CPU × RegisterMachine),
      NativeSchedule call env events out ∧ NativeResult call out ∧
        (∀ group ∈ events, ∀ a ∈ nativeAccess group, CallAccess call.parent a) ∧
        CallableTrace call.geometry events :=
  run_linux call env
