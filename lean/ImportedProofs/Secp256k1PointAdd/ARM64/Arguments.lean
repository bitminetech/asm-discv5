import ImportedProofs.Secp256k1PointAdd.ARM64.Code

namespace Discv5.Imported.Secp256k1PointAdd.ARM64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.ARM64.Imported
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)

def operandPointer (s : Arm64.State) : Operand → BitVec 64
  | .localSlot slot => s.sp + BitVec.ofNat 64 slot.offset
  | .b3 => s.readReg64 .x27

structure Prepared (stage : Stage) (s t : Arm64.State) : Prop where
  pc : t.pc = s.pc + 16#64
  live : t.status = s.status
  stack : t.sp = s.sp
  output : t.readReg64 .x0 = s.sp + BitVec.ofNat 64 stage.result.offset
  left : t.readReg64 .x1 = operandPointer s stage.left
  right : t.readReg64 .x2 = operandPointer s stage.right
  modulus : t.readReg64 .x3 = s.readReg64 .x28
  savedOutput : t.readReg64 .x19 = s.readReg64 .x19
  savedB3 : t.readReg64 .x27 = s.readReg64 .x27
  savedModulus : t.readReg64 .x28 = s.readReg64 .x28
  memory : t.mem = s.mem

set_option maxHeartbeats 6000000 in
theorem arguments_effect (stage : Stage) (s : Arm64.State) :
    Prepared stage s (runDecoded (arguments stage) s) := by
  rcases stage with ⟨operation, result, left, right⟩
  have offset (slot : Slot) : BitVec.setWidth 64 (BitVec.ofNat 12 slot.offset) =
      BitVec.ofNat 64 slot.offset := by cases slot <;> decide +kernel
  cases left <;> cases right <;> constructor <;>
    simp (config := {decide := true}) [arguments, operandAddress, operandPointer, runDecoded,
      address, mov, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execLogicalShift,
      Arm64.evalAddSub, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.State.advancePC,
      Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64, Arm64.State.writeReg,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2,
      Arm64.Reg.x3, Arm64.Reg.x27, Arm64.Reg.x28, addWithCarry64_add,
      BitVec.add_assoc, offset]

end Discv5.Imported.Secp256k1PointAdd.ARM64
