import ImportedProofs.Secp256k1LiftX.ARM64.Arguments

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (Instr State Reg)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock readLimbs)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (movz)

private def xor (dest left right : Reg) : Instr := .logicalShift .W64 .EOR dest left right .LSL 0
private def or (dest left right : Reg) : Instr := .logicalShift .W64 .ORR dest left right .LSL 0

def compareSquare : List Instr :=
  [address .x15 .sp 96,
   .ldp .W64 false .x9 .x10 (.Offset .x15 0), .ldp .W64 false .x11 .x12 (.Offset .x15 16),
   address .x15 .sp 32,
   .ldp .W64 false .x13 .x14 (.Offset .x15 0), .ldp .W64 false .x15 .x16 (.Offset .x15 16),
   xor .x9 .x9 .x13, xor .x10 .x10 .x14, xor .x11 .x11 .x15, xor .x12 .x12 .x16,
   or .x9 .x9 .x10, or .x11 .x11 .x12, or .x9 .x9 .x11, movz .x0 5]

def rejectSquare : Instr := .cbz .W64 true .x9 0x88

theorem root_check_code : Block.checkRoot.ops = compareSquare ++ [rejectSquare] := by decide +kernel

def difference (a b : Words) : Word :=
  ((a.low ^^^ b.low) ||| (a.midLow ^^^ b.midLow)) ||| ((a.midHigh ^^^ b.midHigh) ||| (a.high ^^^ b.high))

theorem difference_zero (a b : Words) : difference a b = 0#64 ↔ a = b := by
  cases a
  cases b
  simp only [difference, Words.mk.injEq, BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, and_assoc]

structure SquareScan (s t : State) : Prop where
  difference : t.readReg64 .x9 = difference (readLimbs s.mem (s.sp + 96#64)) (readLimbs s.mem (s.sp + 32#64))
  code : t.readReg64 .x0 = 5#64
  pc : t.pc = s.pc + 56#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  output : t.readReg64 .x19 = s.readReg64 .x19
  parity : t.readReg64 .x21 = s.readReg64 .x21
  modulus : t.readReg64 .x28 = s.readReg64 .x28
  live : t.status = s.status

set_option maxRecDepth 16000 in
set_option maxHeartbeats 9500000 in
theorem scan_square (s : State) (squared : ReadBlock s.mem (s.sp + 96#64))
    (rhs : ReadBlock s.mem (s.sp + 32#64)) : SquareScan s (runDecoded compareSquare s) := by
  obtain ⟨a, b, c, d⟩ := squared
  obtain ⟨e, f, g, h⟩ := rhs
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at a b c d e f g h
  constructor <;> simp (config := {decide := true}) [compareSquare, address, movz, xor, or,
    runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
    Arm64.execLdp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x9,
    Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15,
    Arm64.Reg.x16, difference, readLimbs,
    BitVec.add_assoc, a, b, c, d, e, f, g, h]

theorem square_branch (s : State) :
    runDecoded [rejectSquare] s = s.setPC (s.pc + if s.readReg64 .x9 = 0#64 then 4#64 else 0x88#64) := by
  by_cases zero : s.readReg64 .x9 = 0#64 <;>
    simp [rejectSquare, runDecoded, Arm64.execInstWithSvc, Arm64.State.readReg,
      Arm64.State.advancePC, Arm64.State.setPC, zero]

theorem square_gate (s : State) (squared : ReadBlock s.mem (s.sp + 96#64))
    (rhs : ReadBlock s.mem (s.sp + 32#64)) :
    (runDecoded Block.checkRoot.ops s).pc = s.pc +
      if difference (readLimbs s.mem (s.sp + 96#64)) (readLimbs s.mem (s.sp + 32#64)) = 0#64
      then 60#64 else 192#64 := by
  have scanned := scan_square s squared rhs
  rw [root_check_code, run_append, square_branch]
  change (runDecoded compareSquare s).pc + _ = _
  rw [scanned.pc, scanned.difference, BitVec.add_assoc]
  split <;> rfl

end Discv5.Imported.Secp256k1LiftX.ARM64
