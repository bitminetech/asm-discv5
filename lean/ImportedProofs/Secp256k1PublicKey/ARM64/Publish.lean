import ImportedProofs.Secp256k1PublicKey.ARM64.Replay
import Proofs.ModularAdd.ARMMemory
import Proofs.HMACSHA256.ARM64Return

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (movz)
open Crypto.HMACSHA256.ARM64 (restoreCode writeWords)

def publish : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .sp 256),
   .logicalImm .W64 .AND .x9 .x9 1,
   .logicalImm .W64 .ORR .x9 .x9 2,
   .str .B8 .x9 (.Offset .x20 0),
   address .x15 .sp 224,
   .ldp .W64 false .x9 .x10 (.Offset .x15 0),
   .ldp .W64 false .x11 .x12 (.Offset .x15 16),
   address .x15 .x20 1,
   .dataProc1 .W64 .REV .x13 .x12,
   .dataProc1 .W64 .REV .x14 .x11,
   .stp .W64 .x13 .x14 (.Offset .x15 0),
   .dataProc1 .W64 .REV .x13 .x10,
   .dataProc1 .W64 .REV .x14 .x9,
   .stp .W64 .x13 .x14 (.Offset .x15 16),
   movz .x0 0]

def closeFrame : List Instr :=
  .addSubImm .W64 .ADD .sp .sp 288 false :: restoreCode 96

theorem publish_code :
    checkStraightLine program 0xec publish = true ∧
    checkStraightLine program 0x128 closeFrame = true := by decide +kernel

def publishedMemory (s : State) : Arm64.Memory :=
  let y := s.mem.read64 (s.sp + 256#64)
  let tag := ((y &&& 1#64) ||| 2#64).setWidth 8
  let xy := readLimbs s.mem (s.sp + 224#64)
  let output := s.readReg64 .x20
  writeLimbs (s.mem.write8 output tag) (output + 1#64)
    ⟨Arm64.rev64 xy.high, Arm64.rev64 xy.midHigh, Arm64.rev64 xy.midLow, Arm64.rev64 xy.low⟩

structure Published (s t : State) : Prop where
  sp : t.sp = s.sp
  pc : t.pc = s.pc + 60#64
  live : t.status = s.status
  memory : t.mem = publishedMemory s
  status : t.readReg64 .x0 = 0#64
  link : t.readReg64 .lr = s.readReg64 .lr

set_option maxRecDepth 25000 in
set_option maxHeartbeats 12000000 in
set_option linter.unusedSimpArgs false in
theorem publish_effect (s : State) (align : s.spAligned = true)
    (y : s.mem.canRead (s.sp + 256#64) 8 = true)
    (tag : s.mem.canWrite (s.readReg64 .x20) 1 = true)
    (out : WriteBlock s.mem (s.readReg64 .x20 + 1#64))
    (readX : ReadBlock (s.mem.write8 (s.readReg64 .x20)
      (((s.mem.read64 (s.sp + 256#64) &&& 1#64) ||| 2#64).setWidth 8)) (s.sp + 224#64))
    (xKept : readLimbs (s.mem.write8 (s.readReg64 .x20)
      (((s.mem.read64 (s.sp + 256#64) &&& 1#64) ||| 2#64).setWidth 8)) (s.sp + 224#64) =
      readLimbs s.mem (s.sp + 224#64)) :
    Published s (runDecoded publish s) := by
  obtain ⟨r0, r1, r2, r3⟩ := readX
  obtain ⟨w0, w1, w2, w3⟩ := out
  change s.mem.canWrite (s.regs.regs 20#5) 1 = true at tag
  have a : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp align
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.State.readReg, Arm64.RegFile.read,
    Arm64.Reg.x20, BitVec.add_assoc, BitVec.reduceAdd] at r0 r1 r2 r3 w0 w1 w2 w3
  have value1 := congrArg Crypto.P256.ModAdd.Words.low xKept
  have value2 := congrArg Crypto.P256.ModAdd.Words.midLow xKept
  have value3 := congrArg Crypto.P256.ModAdd.Words.midHigh xKept
  have value4 := congrArg Crypto.P256.ModAdd.Words.high xKept
  simp (config := {decide := true}) [readLimbs, Arm64.State.readReg64, Arm64.State.readReg,
    Arm64.RegFile.read, Arm64.Reg.x20, BitVec.add_assoc, BitVec.reduceAdd] at value1 value2 value3 value4
  constructor <;> simp (config := {decide := true}) [
    publish, publishedMemory, address, movz, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execLdr, Arm64.execStr, Arm64.execLdp,
    Arm64.execStp, Arm64.execLogicalImm, Arm64.evalLogical, Arm64.execDataProc1,
    Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned,
    Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.MemWidth.bytes, Arm64.State.writeReg,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC,
    Arm64.State.setMem, Arm64.State.spAligned, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Reg.x0, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11, Arm64.Reg.x12,
    Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x15, Arm64.Reg.x20, Arm64.Reg.lr,
    readLimbs, writeLimbs, writeWords, wordAt,
    BitVec.truncate_eq_setWidth, BitVec.add_assoc, addWithCarry64_add, a, y, tag,
    r0, r1, r2, r3, w0, w1, w2, w3, value1, value2, value3, value4]

def raised (s : State) : State := Crypto.Poly1305.ARM64.releaseLocals s 288

theorem raise_frame (s : State) :
    runDecoded [.addSubImm .W64 .ADD .sp .sp 288 false] s = raised s :=
  Crypto.Poly1305.ARM64.release_locals s 288

theorem close_effect (s : State) (aligned : s.spAligned = true)
    (canRead : ∀ i : Fin 12,
      s.mem.canRead (s.sp + 288#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    runDecoded closeFrame s = Crypto.HMACSHA256.ARM64.restoreState (raised s) 96 := by
  have split : closeFrame =
      [.addSubImm .W64 .ADD .sp .sp 288 false] ++ restoreCode 96 := rfl
  rw [split, Crypto.Poly1305.ARM64.run_append, raise_frame s]
  apply Crypto.HMACSHA256.ARM64.return_code
  · have a : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp aligned
    change (s.sp + 288#64 &&& 15#64) == 0#64
    apply beq_iff_eq.mpr
    apply BitVec.eq_of_toNat_eq
    have h := congrArg BitVec.toNat a
    rw [BitVec.toNat_and, show (15#64 : BitVec 64).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at h ⊢
    rw [BitVec.toNat_add]
    simp only [BitVec.reduceToNat] at h ⊢
    omega
  · exact canRead

open Crypto.HMACSHA256.ARM64 (restoreState restoreRegs savedRegister restored_register)

structure Closed (s t : State) : Prop where
  code : t.readReg64 .x0 = s.readReg64 .x0
  pc : t.pc = s.mem.read64 (s.sp + 296#64)
  stack : t.sp = s.sp + 384#64
  memory : t.mem = s.mem
  live : t.status = s.status
  registers : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) =
    s.mem.read64 (s.sp + 288#64 + BitVec.ofNat 64 (8 * i.val))

set_option maxRecDepth 22000 in
theorem closed_frame (s : State) (aligned : s.spAligned = true)
    (canRead : ∀ i : Fin 12,
      s.mem.canRead (s.sp + 288#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Closed s (runDecoded closeFrame s) := by
  rw [close_effect s aligned canRead]
  constructor
  · simp [raised, Crypto.Poly1305.ARM64.releaseLocals, restoreState, restoreRegs,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC, Arm64.State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write]
  · change s.mem.read64 (s.sp + 288#64 + 8#64) = _
    rw [BitVec.add_assoc]
    rfl
  · change s.sp + 288#64 + 96#64 = _
    rw [BitVec.add_assoc]
    rfl
  · rfl
  · rfl
  · exact restored_register (raised s) 96#64

end Discv5.Imported.Secp256k1PublicKey.ARM64
