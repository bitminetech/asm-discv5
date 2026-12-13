import ImportedProofs.Secp256k1LiftX.ARM64.Children

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (Instr)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)

def Call.setup (site : Call) : List Instr :=
  (match site with
  | .encodeX => [mov .x0 .x19, address .x1 .sp 0, address .x2 .x28 72]
  | .squareX => [address .x0 .sp 32, mov .x1 .x19, mov .x2 .x19]
  | .cubeX => [address .x0 .sp 32, address .x1 .sp 32, mov .x2 .x19]
  | .addSeven => [address .x0 .sp 32, address .x1 .sp 32, .adr false .x2 0xf90]
  | .squareRoot => [address .x0 .sp 64, address .x1 .sp 32, .adr false .x2 0xfbc]
  | .squareY => [address .x0 .sp 96, address .x1 .sp 64, address .x2 .sp 64]
  | .decodeY => [address .x0 .sp 96, address .x1 .sp 64, address .x2 .sp 128]
  | .negateY => [address .x0 .sp 64, address .x1 .sp 160, address .x2 .sp 64]) ++
    [mov .x3 .x28]

theorem Call.setup_code (site : Call) : checkStraightLine image (site.offset - 16) site.setup = true := by
  cases site <;> decide +kernel

def Call.arguments (site : Call) (s : Arm64.State) : Word × Word × Word :=
  match site with
  | .encodeX => (s.readReg64 .x19, s.sp, s.readReg64 .x28 + 72#64)
  | .squareX => (s.sp + 32#64, s.readReg64 .x19, s.readReg64 .x19)
  | .cubeX => (s.sp + 32#64, s.sp + 32#64, s.readReg64 .x19)
  | .addSeven => (s.sp + 32#64, s.sp + 32#64, s.pc + 0xf98#64)
  | .squareRoot => (s.sp + 64#64, s.sp + 32#64, s.pc + 0xfc4#64)
  | .squareY => (s.sp + 96#64, s.sp + 64#64, s.sp + 64#64)
  | .decodeY => (s.sp + 96#64, s.sp + 64#64, s.sp + 128#64)
  | .negateY => (s.sp + 64#64, s.sp + 160#64, s.sp + 64#64)

structure Prepared (site : Call) (s t : Arm64.State) : Prop where
  destination : t.readReg64 .x0 = (site.arguments s).1
  left : t.readReg64 .x1 = (site.arguments s).2.1
  right : t.readReg64 .x2 = (site.arguments s).2.2
  modulus : t.readReg64 .x3 = s.readReg64 .x28
  pc : t.pc = s.pc + 16#64
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  status : t.status = s.status
  outputReg : t.readReg64 .x19 = s.readReg64 .x19
  tagReg : t.readReg64 .x21 = s.readReg64 .x21
  modulusReg : t.readReg64 .x28 = s.readReg64 .x28

set_option maxHeartbeats 4000000 in
theorem Call.prepare (site : Call) (s : Arm64.State) :
    Prepared site s (runDecoded site.setup s) := by
  cases site <;> constructor <;>
    simp (config := {decide := true}) [Call.setup, Call.arguments, address, mov, runDecoded,
      Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal,
      Arm64.shift64, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2,
      Arm64.Reg.x3, Arm64.Reg.x19, Arm64.Reg.x28, Arm64.RegFile.read, Arm64.RegFile.write,
      BitVec.add_assoc]

end Discv5.Imported.Secp256k1LiftX.ARM64
