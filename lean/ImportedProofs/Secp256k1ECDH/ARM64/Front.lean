import ImportedProofs.Secp256k1ECDH.ARM64.Validation
import Proofs.Poly1305.ARM64CallerFrame

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Arm64 (Instr State Reg)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_sub)
open Crypto.Poly1305.ARM64 (checkStraightLine run_append)
open Crypto.HMACSHA256.ARM64 (saveCode enteredState frameMem enter_code)
open Crypto.P256.PointLoad.ARM64 (compareModulus)
open Crypto.X25519.Mul.ARM64 (mov movz)
open Crypto.P256.ModAdd.ARM64 (ReadBlock readLimbs)
open Crypto.P256.PointLoad.ARM64 (limbs modulusLimbs)
open Crypto.Kzg.FrFromDigest (digestWords reverse_load_word)

def setup : List Instr :=
  [.addSubImm .W64 .SUB .sp .sp 288 false, mov .x21 .x0, mov .x19 .x1, mov .x20 .x2,
   .addSubImm .W64 .ADD .x0 .sp 32 false, mov .x1 .x21]

def openFrame : List Instr := saveCode 96 ++ setup

def readScalar : List Instr :=
  [.ldp .W64 false .x12 .x11 (.Offset .x19 0), .ldp .W64 false .x10 .x9 (.Offset .x19 16),
   .dataProc1 .W64 .REV .x9 .x9, .dataProc1 .W64 .REV .x10 .x10,
   .dataProc1 .W64 .REV .x11 .x11, .dataProc1 .W64 .REV .x12 .x12]

def readOrder : List Instr :=
  [movz .x0 4, .adr false .x17 0x1948,
   .ldp .W64 false .x13 .x14 (.Offset .x17 0), .ldp .W64 false .x15 .x16 (.Offset .x17 16)]

def front : List Instr := readScalar ++ readOrder

theorem front_code : checkStraightLine program 0 openFrame = true ∧
    checkStraightLine program 0x3c front = true := by decide +kernel

structure FrontRead (s t : State) : Prop where
  scalar : limbs t = digestWords s.mem (s.readReg64 .x19)
  order : modulusLimbs t = readLimbs s.mem (s.pc + 0x1964#64)
  pc : t.pc = s.pc + 40#64
  sp : t.sp = s.sp
  live : t.status = s.status
  mem : t.mem = s.mem
  output : t.readReg64 .x20 = s.readReg64 .x20
  failure : t.readReg64 .x0 = 4#64

set_option maxRecDepth 22000 in
set_option maxHeartbeats 6000000 in
set_option linter.unusedSimpArgs false in
theorem read_front (s : State) (scalar : ReadBlock s.mem (s.readReg64 .x19))
    (constants : ReadBlock s.mem (s.pc + 0x1964#64)) :
    FrontRead s (runDecoded (readScalar ++ readOrder) s) := by
  obtain ⟨a, b, c, d⟩ := scalar
  obtain ⟨e, f, g, h⟩ := constants
  change s.mem.canRead (s.regs.regs 19#5) 8 = true at a
  change s.mem.canRead (s.regs.regs 19#5 + 8#64) 8 = true at b
  change s.mem.canRead (s.regs.regs 19#5 + 16#64) 8 = true at c
  change s.mem.canRead (s.regs.regs 19#5 + 24#64) 8 = true at d
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at f g h
  constructor <;> simp (config := {decide := true})
    [readScalar, readOrder, movz, runDecoded, Arm64.execInstWithSvc,
      Arm64.execLdp, Arm64.execDataProc1, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.Memory.readSized,
      Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg,
      Arm64.State.writeReg64, Arm64.State.setPC, Arm64.State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x9, Arm64.Reg.x10,
      Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15,
      Arm64.Reg.x16, Arm64.Reg.x17, Arm64.Reg.x19, Arm64.Reg.x20, limbs, modulusLimbs,
      digestWords, readLimbs, reverse_load_word, BitVec.add_assoc, a, b, c, d, e, f, g, h]

def opened (s : State) := runDecoded setup (enteredState s 96)

structure OpenFrame (s t : State) : Prop where
  scalar : t.readReg64 .x19 = s.readReg64 .x1
  destination : t.readReg64 .x20 = s.readReg64 .x2
  peer : t.readReg64 .x1 = s.readReg64 .x0
  buffer : t.readReg64 .x0 = s.sp - 384#64 + 32#64
  stack : t.sp = s.sp - 384#64
  pc : t.pc = s.pc + 52#64
  live : t.status = s.status
  mem : t.mem = frameMem s 96

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
set_option linter.unusedSimpArgs false in
theorem open_frame (s : State) (aligned : s.spAligned = true)
    (spilled : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writes : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    OpenFrame s (runDecoded openFrame s) := by
  have model : runDecoded openFrame s = opened s := by
    rw [openFrame, run_append]
    exact congrArg (runDecoded setup) (enter_code s 96#64 aligned spilled writes)
  rw [model]
  have sub : (Arm64.AddWithCarry64 (s.sp - 96#64) (~~~288#64) true).1 = s.sp - 384#64 := by
    rw [addWithCarry64_sub]
    bv_omega
  constructor <;> simp (config := {decide := true}) [opened, setup, enteredState, mov, runDecoded,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execLogicalShift,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.checkRegSPAligned,
    Arm64.State.spAligned, Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64,
    Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setMem,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x19,
    Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x2, Arm64.Reg.x29, spilled, BitVec.add_assoc]
  all_goals simp [addWithCarry64_sub, Arm64.AddWithCarry64, sub]
  all_goals bv_omega

end Discv5.Imported.Secp256k1ECDH.ARM64
