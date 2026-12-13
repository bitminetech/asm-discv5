import ImportedProofs.Secp256k1PublicKey.ARM64.Replay
import ImportedProofs.Secp256k1PointAdd.ARM64.Copy

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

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
  captureScalar ++ [.adr false .x17 0x1b98] ++ copy32 .x17 .sp 0 32 ++
    copy32 .x17 .sp 32 64 ++ [.adr false .x17 0x1a94] ++ copy32 .x17 .sp 40 96 ++
    argumentRegisters

def prepareAffine : List Instr := [address .x0 .sp 224, address .x1 .sp 128]

theorem argument_code :
    checkStraightLine program 0x74 prepareMul = true ∧
    checkStraightLine program 0xe0 prepareAffine = true := by decide +kernel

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

structure Copied (s t : State) (src dst : BitVec 64) : Prop where
  sp : t.sp = s.sp
  pc : t.pc = s.pc + 24#64
  live : t.status = s.status
  mem : t.mem = writeLimbs s.mem dst (readLimbs s.mem src)
  pool : t.readReg64 .x17 = s.readReg64 .x17
  output : t.readReg64 .x20 = s.readReg64 .x20

set_option maxRecDepth 13000 in
set_option maxHeartbeats 8000000 in
set_option linter.unusedSimpArgs false in
theorem copy_effect (s : State) (a b : Nat) (asImm : a < 4096) (bsImm : b < 4096)
    (aligned : s.spAligned = true)
    (read : ReadBlock s.mem (s.readReg64 .x17 + BitVec.ofNat 64 a))
    (write : WriteBlock s.mem (s.sp + BitVec.ofNat 64 b)) :
    Copied s (runDecoded (copy32 .x17 .sp a b) s)
      (s.readReg64 .x17 + BitVec.ofNat 64 a) (s.sp + BitVec.ofNat 64 b) := by
  obtain ⟨r0, r1, r2, r3⟩ := read
  obtain ⟨w0, w1, w2, w3⟩ := write
  have sp := beq_iff_eq.mp aligned
  have imm (n : Nat) (h : n < 4096) :
      (BitVec.ofNat 12 n).setWidth 64 = BitVec.ofNat 64 n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
    rfl
  change s.mem.canRead (s.regs.regs 17#5 + BitVec.ofNat 64 a) 8 = true at r0
  change s.mem.canRead (s.regs.regs 17#5 + BitVec.ofNat 64 a + 8#64) 8 = true at r1
  change s.mem.canRead (s.regs.regs 17#5 + BitVec.ofNat 64 a + 16#64) 8 = true at r2
  change s.mem.canRead (s.regs.regs 17#5 + BitVec.ofNat 64 a + 24#64) 8 = true at r3
  simp only [BitVec.add_assoc] at r1 r2 r3 w1 w2 w3
  constructor <;> simp (config := {decide := true}) [copy32, address, runDecoded,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execLdp, Arm64.execStp,
    Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.spAligned, Arm64.State.readReg,
    Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
    Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x9, Arm64.Reg.x10,
    Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x17, Arm64.Reg.x20,
    readLimbs, writeLimbs, writeWords, wordAt, BitVec.add_assoc, addWithCarry64_add, imm,
    asImm, bsImm, r0, r1, r2, r3, w0, w1, w2, w3, sp]

structure MulArguments (s t : State) : Prop where
  dst : t.readReg64 .x0 = s.sp + 128#64
  scalar : t.readReg64 .x1 = s.sp
  generator : t.readReg64 .x2 = s.sp + 32#64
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

end Discv5.Imported.Secp256k1PublicKey.ARM64
