import ImportedProofs.Secp256k1PointAffine.ARM64.Product

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (call_state)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.P256.ModMul.ARM64 (Operands serial_effect)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame nativeSaved)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

structure ProductInputs (site : ProductSite) (s : Arm64.State) : Prop where
  destination : (site.callee s).readReg64 .x0 = (site.arguments s).1
  left : (site.callee s).readReg64 .x1 = (site.arguments s).2.1
  right : (site.callee s).readReg64 .x2 = (site.arguments s).2.2
  modulus : (site.callee s).readReg64 .x3 = s.readReg64 .x28
  memory : (site.callee s).mem = s.mem
  stack : (site.callee s).sp = s.sp

theorem ProductSite.inputs (site : ProductSite) (s : Arm64.State) : ProductInputs site s := by
  have prepared := site.prepare_effect s
  constructor
  · simpa [ProductSite.callee, ProductSite.call, call_state, reg_set_pc, reg_write_gpr, Arm64.Reg.lr, Arm64.Reg.x0]
      using prepared.destination
  · simpa [ProductSite.callee, ProductSite.call, call_state, reg_set_pc, reg_write_gpr, Arm64.Reg.lr, Arm64.Reg.x1]
      using prepared.left
  · simpa [ProductSite.callee, ProductSite.call, call_state, reg_set_pc, reg_write_gpr, Arm64.Reg.lr, Arm64.Reg.x2]
      using prepared.right
  · simpa [ProductSite.callee, ProductSite.call, call_state, reg_set_pc, reg_write_gpr, Arm64.Reg.lr, Arm64.Reg.x3]
      using prepared.table
  · exact prepared.memory
  · exact prepared.stack

def ProductSite.value (site : ProductSite) (s : Arm64.State) : Nat :=
  Crypto.P256.ModMul.referenceValue (readLimbs s.mem (s.readReg64 .x28)).value
    (readLimbs s.mem (site.arguments s).2.1).value (readLimbs s.mem (site.arguments s).2.2).value

private theorem decode_words (w : Words) : ofLE (toLE 32 w.value) = w.value := by
  have bound : w.value < 256 ^ 32 := w.value_lt
  rw [ofLE_toLE, Nat.mod_eq_of_lt bound]

theorem mul_bound (m a b : Nat) (positive : 0 < m) :
    Crypto.P256.ModMul.referenceValue m a b < m := by
  unfold Crypto.P256.ModMul.referenceValue
  have positiveInt : 0 < (m : Int) := by exact_mod_cast positive
  exact (Int.toNat_lt (Int.emod_nonneg _ (by omega))).mpr (Int.emod_lt_of_pos _ positiveInt)

theorem ProductSite.memory_effect (site : ProductSite) (s : Arm64.State)
    (operands : Operands (site.callee s)) :
    ∃ words : Words, (site.result s).mem = writeLimbs s.mem (site.arguments s).1 words ∧
      words.value = site.value s := by
  have inputs := site.inputs s
  obtain ⟨words, wrote, bytes, _, _⟩ := serial_effect _ operands
  have positive := operands.inverseValid.positive
  rw [inputs.modulus, inputs.memory] at positive
  refine ⟨words, ?_, ?_⟩
  · simpa only [inputs.destination, inputs.memory] using wrote
  · rw [Crypto.P256.ModMul.referenceBytes, decode_words, decode_words, decode_words,
      inputs.left, inputs.right, inputs.modulus, inputs.memory] at bytes
    have valueEq := congrArg ofLE bytes
    unfold ProductSite.value
    have bound := (mul_bound _ (readLimbs s.mem (site.arguments s).2.1).value
      (readLimbs s.mem (site.arguments s).2.2).value positive).trans
      (readLimbs s.mem (s.readReg64 .x28)).value_lt
    change _ < 256 ^ 32 at bound
    rwa [decode_words, ofLE_toLE, Nat.mod_eq_of_lt bound] at valueEq

theorem ProductSite.output (site : ProductSite) (s : Arm64.State)
    (operands : Operands (site.callee s)) :
    (readLimbs (site.result s).mem (site.arguments s).1).value = site.value s := by
  obtain ⟨words, memory, value⟩ := site.memory_effect s operands
  rw [memory, Crypto.P256.ModPow.ARM64.limbs_written, value]

theorem ProductSite.stack (site : ProductSite) (s : Arm64.State) : (site.result s).sp = s.sp :=
  (Crypto.P256.ModMul.ARM64.stack_preserved (site.callee s)).trans (site.inputs s).stack

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem product_registers (s : Arm64.State) :
    RegisterFrame nativeSaved s (runDecoded Crypto.P256.ModMul.ARM64.code s) :=
  decoded_register_frame nativeSaved Crypto.P256.ModMul.ARM64.code s (by decide +kernel)

theorem ProductSite.saved (site : ProductSite) (s : Arm64.State) (r : BitVec 5)
    (saved : nativeSaved r.toNat = true) (notLink : r ≠ 30#5) :
    (site.result s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  have ready : RegisterFrame nativeSaved s (site.prepared s) := by
    apply decoded_register_frame
    cases site <;> decide +kernel
  have preserve : (site.callee s).readReg64 (.gpr r) = (site.prepared s).readReg64 (.gpr r) := by
    unfold ProductSite.callee ProductSite.call
    rw [call_state, reg_set_pc, Arm64.Reg.lr, reg_write_gpr]
    by_cases zero : r = 31#5 <;> simp [notLink, zero, Arm64.State.readReg64, Arm64.RegFile.read]
  exact ((product_registers (site.callee s)).regs r saved).trans (preserve.trans (ready.regs r saved))

end Discv5.Imported.Secp256k1PointAffine.ARM64
