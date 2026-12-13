import ImportedProofs.Secp256k1Verify.ARM64.PrepareCode

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (Instr Reg State)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (movz)
open Crypto.HMACSHA256.ARM64 (writeWords)

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

structure Copied (s t : State) (destination source : Reg) (outOff inOff : Nat) : Prop where
  memory : t.mem = writeLimbs s.mem (s.readReg64 destination + BitVec.ofNat 64 outOff)
    (readLimbs s.mem (s.readReg64 source + BitVec.ofNat 64 inOff))
  pc : t.pc = s.pc + 24#64
  stack : t.sp = s.sp
  source : t.readReg64 source = s.readReg64 source
  output : t.readReg64 .x22 = s.readReg64 .x22
  orderPtr : t.readReg64 .x26 = s.readReg64 .x26
  live : t.status = s.status

open Arm64 in
set_option linter.unusedSimpArgs false in
theorem copy_limbs (s : State) (destination source : Reg) (outOff inOff : Nat)
    (destReg : destination = .sp ∨ destination = .x16)
    (sourceReg : source = .x17 ∨ source = .x26)
    (outputFits : outOff < 4096) (inputFits : inOff < 4096)
    (reads : ReadBlock s.mem (s.readReg64 source + BitVec.ofNat 64 inOff))
    (writes : WriteBlock s.mem (s.readReg64 destination + BitVec.ofNat 64 outOff)) :
    Copied s (runDecoded (copyLimbs destination source outOff inOff) s) destination source outOff inOff := by
  have immediate (off : Nat) (small : off < 4096) :
      (BitVec.ofNat 12 off).setWidth 64 = BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt small]
  obtain ⟨a, b, c, d⟩ := reads
  obtain ⟨e, f, g, h⟩ := writes
  rcases destReg with rfl | rfl <;> rcases sourceReg with rfl | rfl <;>
    simp (config := {decide := true}) [State.readReg64, RegFile.read, BitVec.add_assoc] at a b c d e f g h <;>
    constructor <;> simp (config := {decide := true}) [copyLimbs, address, runDecoded, execInstWithSvc,
      execAddSubImm, evalAddSub, addWithCarry64_add, execLdp, execStp, State.writeReg, State.readReg,
      State.readReg64, State.writeReg64, State.setMem, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, MemWidth.bytes, Memory.readSized, Memory.writeSized, State.advancePC, RegFile.write,
      RegFile.read, Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x13, Reg.x14, Reg.x16, Reg.x17,
      Reg.x22, Reg.x26, BitVec.add_assoc, immediate outOff outputFits, immediate inOff inputFits,
      a, b, c, d, e, f, g, h, readLimbs, writeLimbs, writeWords, wordAt, canWrite_write64,
      BitVec.truncate_eq_setWidth]

structure SetOne (s t : State) : Prop where
  memory : t.mem = writeLimbs s.mem (s.sp + 768#64) ⟨1#64, 0#64, 0#64, 0#64⟩
  pc : t.pc = s.pc + 16#64
  stack : t.sp = s.sp
  output : t.readReg64 .x22 = s.readReg64 .x22
  orderPtr : t.readReg64 .x26 = s.readReg64 .x26
  live : t.status = s.status

open Arm64 in
theorem set_one (s : State) (writable : WriteBlock s.mem (s.sp + 768#64)) :
    SetOne s (runDecoded storeOne s) := by
  obtain ⟨a, b, c, d⟩ := writable
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at a b c d
  constructor <;> simp (config := {decide := true}) [storeOne, address, movz, runDecoded,
    execInstWithSvc, execAddSubImm, evalAddSub, addWithCarry64_add, execMoveWide, execStp,
    State.writeReg, State.readReg, State.readReg64, State.writeReg64, State.setMem,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.writeSized, State.advancePC, RegFile.write, RegFile.read, Reg.x9, Reg.x13,
    BitVec.add_assoc, a, b, c, d, writeLimbs, writeWords, wordAt, canWrite_write64,
    BitVec.truncate_eq_setWidth]

theorem set_one_value (s : State) (writable : WriteBlock s.mem (s.sp + 768#64)) :
    (readLimbs (runDecoded storeOne s).mem (s.sp + 768#64)).value = 1 := by
  rw [(set_one s writable).memory, Crypto.P256.ModPow.ARM64.limbs_written]
  rfl

end Discv5.Imported.Secp256k1Verify.ARM64
