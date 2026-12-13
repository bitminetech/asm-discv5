import ImportedProofs.Secp256k1Decompress.ARM64.Code
import Proofs.ModularAdd.ARMMemory

namespace Discv5.Imported.Secp256k1Decompress.ARM64

open Arm64 (State Instr rev64)
open Crypto.ARM64.Imported
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (movz)
open Crypto.HMACSHA256.ARM64 (writeWords)

inductive Coordinate
  | x | y

def Coordinate.offset : Coordinate → BitVec 64
  | .x => 0
  | .y => 32

def Coordinate.localOffset : Coordinate → Nat
  | .x => 96
  | .y => 128

def Coordinate.code : Coordinate → List Instr
  | .x => loadCoordinate 96 ++ storeCoordinate .x20
  | .y => loadCoordinate 128 ++ [address .x15 .x20 32] ++ storeCoordinate .x15

def reversed (value : Words) : Words :=
  ⟨rev64 value.high, rev64 value.midHigh, rev64 value.midLow, rev64 value.low⟩

theorem publish_pieces : publish = Coordinate.x.code ++ Coordinate.y.code ++ [movz .x0 0] := rfl

structure Published (s t : State) (coordinate : Coordinate) : Prop where
  memory : t.mem = writeLimbs s.mem (s.readReg64 .x20 + coordinate.offset)
    (reversed (readLimbs s.mem (s.sp + BitVec.ofNat 64 coordinate.localOffset)))
  pc : t.pc = s.pc + BitVec.ofNat 64 (4 * coordinate.code.length)
  live : t.status = s.status
  stack : t.sp = s.sp
  destination : t.readReg64 .x20 = s.readReg64 .x20

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 12000 in
set_option linter.unusedSimpArgs false in
theorem publish_coordinate (coordinate : Coordinate) (s : State)
    (read : ReadBlock s.mem (s.sp + BitVec.ofNat 64 coordinate.localOffset))
    (write : WriteBlock s.mem (s.readReg64 .x20 + coordinate.offset)) :
    Published s (runDecoded coordinate.code s) coordinate := by
  obtain ⟨r0, r1, r2, r3⟩ := read
  obtain ⟨w0, w1, w2, w3⟩ := write
  cases coordinate <;>
    simp [Coordinate.offset, Coordinate.localOffset, Arm64.State.readReg64, Arm64.State.readReg,
      Arm64.RegFile.read, Arm64.Reg.x20, BitVec.add_assoc] at r0 r1 r2 r3 w0 w1 w2 w3 <;>
    constructor <;>
    simp (config := {decide := true}) [Coordinate.code, Coordinate.offset, Coordinate.localOffset,
      loadCoordinate, storeCoordinate, reversed, address, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execLdp, Arm64.execStp, Arm64.execDataProc1,
      Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned, Arm64.evalAddrMode,
      Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.State.writeReg, Arm64.State.readReg,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setMem,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11,
      Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x20,
      readLimbs, writeLimbs, writeWords, wordAt,
      BitVec.truncate_eq_setWidth, BitVec.add_assoc, addWithCarry64_add,
      r0, r1, r2, r3, w0, w1, w2, w3]

end Discv5.Imported.Secp256k1Decompress.ARM64
