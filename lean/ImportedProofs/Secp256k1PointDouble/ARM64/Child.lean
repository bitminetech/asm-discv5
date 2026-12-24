import ImportedProofs.Secp256k1PointDouble.ARM64.Code
import ImportedProofs.Secp256k1PointDouble.Field
import Proofs.ModularAdd.ARMEqual
import Proofs.ModularSub.ARMEqual
import Proofs.P256ModPow.ARMEqual
import Proofs.P256ModPow.ARMInvocation

namespace Discv5.Imported.Secp256k1PointDouble.ARM64

open Crypto.ARM64.Imported
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (Access ReadBlock WriteBlock readLimbs writeLimbs)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame nativeSaved)
open EthLib.Base.ByteOrder (ofLE toLE)

def childCode : Operation → List Arm64.Instr
  | .add => Crypto.P256.ModAdd.ARM64.code
  | .sub => Crypto.P256.ModSub.ARM64.code
  | .mul => Crypto.P256.ModMul.ARM64.code

def childInstructions : Operation → List (Array UInt8)
  | .add => Crypto.P256.ModAdd.ARM64.instructions
  | .sub => Crypto.P256.ModSub.ARM64.instructions
  | .mul => Crypto.P256.ModMul.ARM64.instructions

def childImage (op : Operation) := routineImage (childInstructions op)

def childProgram (base : BitVec 64) (op : Operation) : Arm64.Program :=
  childImage op (base + BitVec.ofNat 64 (childOffset op))

theorem childProgram_base (base : BitVec 64) (op : Operation) :
    (childProgram base op).base = base + BitVec.ofNat 64 (childOffset op) := by
  cases op <;> rfl

def childSteps : Operation → Nat
  | .add => 23
  | .sub => 22
  | .mul => 218

theorem child_length (op : Operation) : (childCode op).length = childSteps op := by
  cases op
  · exact Crypto.P256.ModAdd.ARM64.verified_code.1
  · exact Crypto.P256.ModSub.ARM64.verified_code.1
  · exact Crypto.P256.ModMul.ARM64.verified_code.1

theorem child_decode (op : Operation) :
    checkStraightLine (childImage op) 0 (childCode op) =
      true := by
  cases op
  · exact Crypto.P256.ModAdd.ARM64.verified_code.2.1
  · exact Crypto.P256.ModSub.ARM64.verified_code.2.1
  · exact Crypto.P256.ModMul.ARM64.verified_code.2

structure FieldAccess (s : Arm64.State) : Prop where
  blocks : Access s
  modulus : (readLimbs s.mem (s.readReg64 .x3)).value = prime
  inverseRead : s.mem.canRead (s.readReg64 .x3 + 32#64) 8 = true
  inverse : Crypto.P256.ModMul.ARM64.inverse s = 0xd838091dd2253531
  leftReduced : (readLimbs s.mem (s.readReg64 .x1)).value < prime
  rightReduced : (readLimbs s.mem (s.readReg64 .x2)).value < prime

structure ChildEffect (op : Operation) (s out : Arm64.State) : Prop where
  returns : out.pc = s.readReg64 .lr
  live : out.status = s.status
  stack : out.sp = s.sp
  preserved : RegisterFrame nativeSaved s out
  memory : ∃ words : Words, out.mem = writeLimbs s.mem (s.readReg64 .x0) words ∧
    words.value = op.residue (readLimbs s.mem (s.readReg64 .x1)).value
      (readLimbs s.mem (s.readReg64 .x2)).value

private theorem unbytes (w : Words) : ofLE (toLE 32 w.value) = w.value := by
  rw [EthLib.Base.ByteOrder.ofLE_toLE]
  exact Nat.mod_eq_of_lt (show w.value < 256 ^ 32 from w.value_lt)

private theorem mul_access {s : Arm64.State} (h : FieldAccess s) :
    Crypto.P256.ModMul.ARM64.Operands s := by
  refine ⟨h.blocks.left, h.blocks.right, h.blocks.modulus, h.inverseRead, ?_,
    h.blocks.output, h.modulus ▸ h.rightReduced⟩
  rw [h.modulus, h.inverse]
  exact ⟨prime_positive, by decide +kernel⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
theorem child_effect (op : Operation) (s : Arm64.State) (h : FieldAccess s) :
    ChildEffect op s (runDecoded (childCode op) s) := by
  have left := h.modulus.symm ▸ h.leftReduced
  have right := h.modulus.symm ▸ h.rightReduced
  cases op with
  | add =>
    obtain ⟨memory, live, pc, stack⟩ := Crypto.P256.ModAdd.ARM64.serial_effect s h.blocks
    refine ⟨pc, live, stack, decoded_register_frame nativeSaved _ s (by decide +kernel), ⟨_, memory, ?_⟩⟩
    simpa only [Operation.residue, h.modulus] using
      Crypto.P256.ModAdd.selectLimbs_value _ _ _ left right
  | sub =>
    obtain ⟨memory, live, pc, stack⟩ := Crypto.P256.ModSub.ARM64.serial_effect s h.blocks
    refine ⟨pc, live, stack, decoded_register_frame nativeSaved _ s (by decide +kernel), ⟨_, memory, ?_⟩⟩
    simpa only [Operation.residue, h.modulus] using
      Crypto.P256.ModAdd.subtractResidues_value _ _ _ left right
  | mul =>
    obtain ⟨w, memory, result, pc, live⟩ := Crypto.P256.ModMul.ARM64.serial_effect s (mul_access h)
    refine ⟨pc, live, Crypto.P256.ModMul.ARM64.stack_preserved s,
      decoded_register_frame nativeSaved _ s (by decide +kernel), ⟨w, memory, ?_⟩⟩
    have numeric := congrArg ofLE result
    simp only [Crypto.P256.ModMul.referenceBytes, unbytes, h.modulus] at numeric
    rw [EthLib.Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt] at numeric
    · exact numeric
    · exact Nat.lt_of_lt_of_le (residue_reduced .mul _ _) prime_le_radix

end Discv5.Imported.Secp256k1PointDouble.ARM64
