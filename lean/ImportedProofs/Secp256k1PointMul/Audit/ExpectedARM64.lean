import ImportedProofs.Secp256k1PointMul.ARM64.Equal

open Crypto.Baseline Crypto.ARM64.Imported
open Discv5.Imported.Secp256k1PointMul.ARM64

example : Stateless.Equal ARM64.crypto_secp256k1_point_mul.requirements :=
  ARM64.crypto_secp256k1_point_mul.equal

example : privateBytes = 928 := rfl
example : instructionCount = 1576770 := by decide +kernel

example {base : Word} (inv : Invocation base) (env : Environment inv) (tick : Nat) (fpcr : BitVec 32) :
    ∃ events out, ScalarSchedule (base := base) env tick ⟨inv.cpu, fpcr⟩ events out ∧
      out.fpcr = fpcr ∧ CallResult inv out.cpu ∧ events.length = instructionCount ∧
      (∀ e ∈ events, e.pc ≠ inv.cpu.readReg64 .lr) ∧
      (∀ e ∈ events, CallAccess (scopeAt base inv.cpu) (observedAccessEvent e)) :=
  execute_framed inv env tick fpcr
