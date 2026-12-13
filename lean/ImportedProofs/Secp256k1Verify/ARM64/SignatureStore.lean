import ImportedProofs.Secp256k1Verify.ARM64.SignatureCode

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State Reg)
open Crypto.ARM64.Imported
open Crypto.P256.ModAdd.ARM64 (WriteBlock writeLimbs wordAt)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.HMACSHA256.ARM64 (writeWords)

set_option maxRecDepth 12000

structure StoredScalar (s t : State) (offset : Nat) : Prop where
  memory : t.mem = writeLimbs s.mem (s.sp + BitVec.ofNat 64 offset) (loadedLimbs s)
  pc : t.pc = s.pc + 12#64
  stack : t.sp = s.sp
  signature : t.readReg64 .x21 = s.readReg64 .x21
  hash : t.readReg64 .x20 = s.readReg64 .x20
  output : t.readReg64 .x22 = s.readReg64 .x22
  result : t.readReg64 .x23 = s.readReg64 .x23
  order : t.readReg64 .x26 = s.readReg64 .x26
  live : t.status = s.status

open Arm64 in
set_option maxHeartbeats 3500000 in
theorem store_scalar (s : State) (offset : Nat) (fits : offset < 4096)
    (writable : WriteBlock s.mem (s.sp + BitVec.ofNat 64 offset)) :
    StoredScalar s (runDecoded (storeScalar offset) s) offset := by
  obtain ⟨w0, w1, w2, w3⟩ := writable
  simp only [BitVec.add_assoc] at w0 w1 w2 w3
  have immediate : (BitVec.ofNat 12 offset).setWidth 64 = BitVec.ofNat 64 offset := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt fits]
  constructor <;>
    simp (config := {decide := true}) [storeScalar, address, runDecoded, execInstWithSvc, execAddSubImm,
      evalAddSub, addWithCarry64_add, execStp, State.writeReg, State.readReg, State.readReg64,
      State.writeReg64, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      MemWidth.bytes, Memory.writeSized, State.advancePC, RegFile.write, RegFile.read, Reg.x9,
      Reg.x10, Reg.x11, Reg.x12, Reg.x15, w0, w1, w2, w3, BitVec.add_assoc, loadedLimbs, writeLimbs,
      writeWords, wordAt, BitVec.truncate_eq_setWidth, immediate, State.setMem, canWrite_write64]

end Discv5.Imported.Secp256k1Verify.ARM64
