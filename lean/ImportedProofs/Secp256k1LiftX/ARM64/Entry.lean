import ImportedProofs.Secp256k1LiftX.ARM64.LocalReplay
import Proofs.P256ModPow.ARMCode

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (Instr State AddWithCarry32 ConditionHolds)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (saveCode frameMem enteredState enter_code)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.X25519.Mul.ARM64 (mov movz)

def setup : List Instr :=
  [.addSubImm .W64 .SUB .sp .sp 192 false, mov .x19 .x0, mov .x20 .x1,
   .adr false .x28 0xf00, movz .x0 5]

def testTag : List Instr :=
  [.ldr .W32 .B8 false .x21 (.Offset .x20 0),
   .addSubImm .W32 .SUB .x9 .x21 2 false,
   .addSubImm .W32 .SUBS .xzr .x9 1 false, .bCond .HI 0x180]

theorem tag_code : Block.tag.ops = saveCode 96 ++ setup ++ testTag := by decide +kernel

structure SaveAccess (s : State) : Prop where
  aligned : s.spAligned = true
  frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64
  saved : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true

structure Opened (s t : State) : Prop where
  pc : t.pc = s.pc + 0x30#64
  sp : t.sp = s.sp - 288#64
  memory : t.mem = frameMem s 96#64
  output : t.readReg64 .x19 = s.readReg64 .x0
  input : t.readReg64 .x20 = s.readReg64 .x1
  modulus : t.readReg64 .x28 = s.pc + BitVec.ofNat 64 modulusOffset
  statusCode : t.readReg64 .x0 = 5#64
  running : t.status = s.status

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8500000 in
theorem open_frame (s : State) (access : SaveAccess s) :
    Opened s (runDecoded (saveCode 96 ++ setup) s) := by
  rw [run_append, show runDecoded (saveCode 96) s = enteredState s 96 from
    enter_code s 96#64 access.aligned access.frameAligned access.saved]
  have subtract : (Arm64.AddWithCarry64 (s.sp - 96#64) 18446744073709551423#64 true).1 = s.sp - 288#64 := by
    rw [show (18446744073709551423#64 : Word) = ~~~192#64 from rfl, addWithCarry64_sub, BitVec.sub_sub]
    rfl
  constructor <;>
    simp (config := {decide := true}) [setup, enteredState, mov, movz, runDecoded,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execLogicalShift,
      Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.execMoveWide,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.setPC, Arm64.State.advancePC,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.write, Arm64.RegFile.read,
      Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x28,
      Arm64.State.setMem, subtract, modulusOffset, BitVec.add_assoc]

private def rejectTag (b : BitVec 8) : Bool :=
  let tag : BitVec 32 := b.setWidth 32
  let adjusted := (AddWithCarry32 tag (~~~2#32) true).1
  ConditionHolds .HI (AddWithCarry32 adjusted (~~~1#32) true).2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem rejectTag_eq (b : BitVec 8) :
    rejectTag b = (b != 2#8 && b != 3#8) := by
  have checked : (List.range 256).all (fun n =>
      rejectTag (BitVec.ofNat 8 n) == (BitVec.ofNat 8 n != 2#8 && BitVec.ofNat 8 n != 3#8)) = true := by
    decide +kernel
  have bounded : b.toNat < 256 := b.isLt
  have found := List.all_eq_true.mp checked b.toNat (List.mem_range.mpr bounded)
  simpa only [BitVec.ofNat_toNat, beq_iff_eq] using found

structure TagRead (s t : State) : Prop where
  pc : t.pc = s.pc + if s.mem.read8 (s.readReg64 .x20) = 2#8 ∨
      s.mem.read8 (s.readReg64 .x20) = 3#8 then 16#64 else 0x18c#64
  memory : t.mem = s.mem
  sp : t.sp = s.sp
  x0 : t.readReg64 .x0 = s.readReg64 .x0
  x19 : t.readReg64 .x19 = s.readReg64 .x19
  x20 : t.readReg64 .x20 = s.readReg64 .x20
  x21 : t.readReg64 .x21 = (s.mem.read8 (s.readReg64 .x20)).setWidth 64
  x28 : t.readReg64 .x28 = s.readReg64 .x28
  running : t.status = s.status

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8500000 in
theorem read_tag (s : State) (access : s.mem.canRead (s.regs.regs 20#5) 1 = true) :
    TagRead s (runDecoded testTag s) := by
  have branch : ConditionHolds .HI
      (AddWithCarry32
        (AddWithCarry32 ((s.mem.read8 (s.regs.regs 20#5)).setWidth 32) 4294967293#32 true).1
        4294967294#32 true).2 = _ := rejectTag_eq (s.mem.read8 (s.regs.regs 20#5))
  constructor <;> simp (config := {decide := true}) [testTag, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLdr, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.Memory.readSized, access, Arm64.State.readReg,
    Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.RegFile.read,
    Arm64.RegFile.write, Arm64.Reg.x9, Arm64.Reg.x20, Arm64.Reg.x21,
    Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setPState,
    Arm64.State.readReg32, BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le,
    Arm64.execAddSubImm, Arm64.evalAddSub, BitVec.add_assoc, branch]
  all_goals repeat' split <;> simp_all

end Discv5.Imported.Secp256k1LiftX.ARM64
