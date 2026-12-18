import ImportedProofs.Secp256k1ECDH.ARM64.Front
import ImportedProofs.Secp256k1PointAdd.ARM64.Copy

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (Instr State)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Secp256k1PointAdd.ARM64 (copy32)

def captureScalar : List Instr :=
  [address .x15 .sp 0, .stp .W64 .x9 .x10 (.Offset .x15 0),
   .stp .W64 .x11 .x12 (.Offset .x15 16)]

def argumentRegisters : List Instr :=
  [address .x0 .sp 128, address .x1 .sp 0, address .x2 .sp 32]

def prepareMul : List Instr :=
  captureScalar ++ argumentRegisters

def prepareAffine : List Instr := [address .x0 .sp 224, address .x1 .sp 128]

theorem argument_code :
    checkStraightLine program 0x88 prepareMul = true ∧
    checkStraightLine program 0xa4 prepareAffine = true := by decide +kernel

structure Captured (s t : State) : Prop where
  sp : t.sp = s.sp
  pc : t.pc = s.pc + 12#64
  live : t.status = s.status
  mem : t.mem = writeLimbs s.mem s.sp (limbs s)
  output : t.readReg64 .x20 = s.readReg64 .x20

set_option maxHeartbeats 6500000 in
set_option linter.unusedSimpArgs false in
theorem capture_effect (s : State) (aligned : s.spAligned = true)
    (write : WriteBlock s.mem s.sp) : Captured s (runDecoded captureScalar s) := by
  obtain ⟨w0, w1, w2, w3⟩ := write
  have sp := beq_iff_eq.mp aligned
  constructor <;> simp (config := {decide := true}) [captureScalar, address, runDecoded,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execStp,
    Arm64.Memory.writeSized, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.spAligned,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x15,
    Arm64.Reg.x20, limbs, writeLimbs, writeWords, wordAt, BitVec.add_assoc, addWithCarry64_add,
    w0, w1, w2, w3, sp]

structure MulArguments (s t : State) : Prop where
  dst : t.readReg64 .x0 = s.sp + 128#64
  scalar : t.readReg64 .x1 = s.sp
  peer : t.readReg64 .x2 = s.sp + 32#64
  pc : t.pc = s.pc + 12#64
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  live : t.status = s.status
  output : t.readReg64 .x20 = s.readReg64 .x20

structure AffineArguments (s t : State) : Prop where
  dst : t.readReg64 .x0 = s.sp + 224#64
  point : t.readReg64 .x1 = s.sp + 128#64
  pc : t.pc = s.pc + 8#64
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  live : t.status = s.status
  output : t.readReg64 .x20 = s.readReg64 .x20

set_option linter.unusedSimpArgs false in
theorem mul_arguments (s : State) :
    MulArguments s (runDecoded argumentRegisters s) := by
  constructor <;> simp (config := {decide := true}) [argumentRegisters, address, runDecoded,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.checkRegSPAligned,
    Arm64.State.spAligned, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x20, addWithCarry64_add,
    BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
theorem affine_arguments (s : State) :
    AffineArguments s (runDecoded prepareAffine s) := by
  constructor <;> simp (config := {decide := true}) [prepareAffine, address, runDecoded,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.checkRegSPAligned,
    Arm64.State.spAligned, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x20, addWithCarry64_add, BitVec.add_assoc]

end Discv5.Imported.Secp256k1ECDH.ARM64
