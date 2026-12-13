import ImportedProofs.Secp256k1PointAdd.ARM64.Code
import Proofs.ModularAdd.ARMMemory

namespace Discv5.Imported.Secp256k1PointAdd.ARM64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.ARM64.Imported
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.HMACSHA256.ARM64 (writeWords)

inductive CopyDirection where
  | first | second | publish

def CopyDirection.src : CopyDirection → Arm64.Reg
  | .first => .x1
  | .second => .x2
  | .publish => .sp

def CopyDirection.dst : CopyDirection → Arm64.Reg
  | .first | .second => .sp
  | .publish => .x19

structure CopyEffect (s t : Arm64.State) (src dst : BitVec 64) : Prop where
  pc : t.pc = s.pc + 24#64
  live : t.status = s.status
  stack : t.sp = s.sp
  first : t.readReg64 .x1 = s.readReg64 .x1
  second : t.readReg64 .x2 = s.readReg64 .x2
  result : t.readReg64 .x19 = s.readReg64 .x19
  b3 : t.readReg64 .x27 = s.readReg64 .x27
  modulus : t.readReg64 .x28 = s.readReg64 .x28
  link : t.readReg64 .lr = s.readReg64 .lr
  memory : t.mem = writeLimbs s.mem dst (readLimbs s.mem src)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
set_option linter.unusedSimpArgs false in
theorem copy_effect (direction : CopyDirection) (fromSlot toSlot : Slot) (s : Arm64.State)
    (read :
      ReadBlock s.mem (s.readReg64 direction.src + BitVec.ofNat 64 fromSlot.offset))
    (write :
      WriteBlock s.mem (s.readReg64 direction.dst + BitVec.ofNat 64 toSlot.offset)) :
    CopyEffect s (runDecoded (copy32 direction.src direction.dst fromSlot.offset toSlot.offset) s)
      (s.readReg64 direction.src + BitVec.ofNat 64 fromSlot.offset)
      (s.readReg64 direction.dst + BitVec.ofNat 64 toSlot.offset) := by
  have imm (slot : Slot) : BitVec.setWidth 64 (BitVec.ofNat 12 slot.offset) =
      BitVec.ofNat 64 slot.offset := by cases slot <;> decide +kernel
  obtain ⟨r0, r1, r2, r3⟩ := read
  obtain ⟨w0, w1, w2, w3⟩ := write
  cases direction <;>
    simp [CopyDirection.src, CopyDirection.dst, Arm64.State.readReg64, Arm64.State.readReg,
      Arm64.RegFile.read, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x19, BitVec.add_assoc] at r0 r1 r2 r3 w0 w1 w2 w3 <;>
    constructor <;>
    simp (config := {decide := true}) [copy32, CopyDirection.src, CopyDirection.dst, address,
      runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execLdp,
      Arm64.execStp, Arm64.checkAddrSPAligned, Arm64.AddrMode.baseReg, Arm64.checkRegSPAligned,
      Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.State.writeReg,
      Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setMem,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.x9, Arm64.Reg.x10,
      Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x19,
      Arm64.Reg.x27, Arm64.Reg.x28, Arm64.Reg.lr, readLimbs, writeLimbs, writeWords, wordAt,
      BitVec.truncate_eq_setWidth, BitVec.add_assoc, addWithCarry64_add, imm,
      r0, r1, r2, r3, w0, w1, w2, w3]

end Discv5.Imported.Secp256k1PointAdd.ARM64
