import Proofs.Discv5DeriveKeysARM64Code
import Proofs.ARM64.ImportedZeroPad

namespace Discv5.DeriveKeys.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (saveCode enteredState frameMem enter_code)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.X25519.Mul.ARM64 (mov)

def frameSP (s : State) := s.sp - 848#64

def preparedMemory (s : State) :=
  (((frameMem s 96#64).write64 (frameSP s + 16#64) 33).write64
    (frameSP s) 64).write64 (frameSP s + 8#64) 24

structure Entered (s t : State) : Prop where
  pc : t.pc = s.pc + 0x58
  stack : t.sp = frameSP s
  key : t.readReg64 .x19 = s.readReg64 .x0
  peer : t.readReg64 .x20 = s.readReg64 .x1
  challenge : t.readReg64 .x21 = s.readReg64 .x2
  ids : t.readReg64 .x22 = s.readReg64 .x3
  output : t.readReg64 .x23 = s.readReg64 .x4
  publicKey : t.readReg64 .x0 = s.readReg64 .x1
  privateKey : t.readReg64 .x1 = s.readReg64 .x0
  shared : t.readReg64 .x2 = frameSP s + 24
  memory : t.mem = preparedMemory s
  live : t.status = s.status

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8500000 in
set_option linter.unusedSimpArgs false in
theorem entry_effect (s : State) (aligned : s.spAligned = true)
    (spilled : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writes : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (frame : (frameSP s &&& 15#64) = 0#64)
    (capacity : (frameMem s 96#64).canWrite (frameSP s) 8 = true)
    (offset : (frameMem s 96#64).canWrite (frameSP s + 8#64) 8 = true)
    (length : (frameMem s 96#64).canWrite (frameSP s + 16#64) 8 = true) :
    Entered s (runDecoded entryCode s) := by
  rw [entryCode, List.append_assoc, List.append_assoc, run_append,
    show runDecoded (saveCode 96) s = enteredState s 96 from
      enter_code s 96#64 aligned spilled writes]
  have sub : (AddWithCarry64 (s.sp - 96#64) 18446744073709550863#64 true).1 = frameSP s := by
    change (AddWithCarry64 (s.sp - 96#64) (~~~752#64) true).1 = frameSP s
    rw [addWithCarry64_sub, BitVec.sub_sub]
    rfl
  constructor <;> simp (config := {decide := true})
    [preparedMemory, header, literal, address, enteredState, mov, runDecoded,
      execInstWithSvc, execAddSubImm, evalAddSub, execLogicalShift, evalLogical,
      shiftVal, shift64, checkRegSPAligned, checkAddrSPAligned, execMoveWide,
      execStr, evalAddrMode, AddrMode.baseReg, Memory.writeSized, State.spAligned,
      State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.advancePC,
      State.setPC, State.setMem, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2,
      Reg.x3, Reg.x4, Reg.x9, Reg.x17, Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x23,
      Reg.x29, addWithCarry64_sub, addWithCarry64_add, sub, spilled, frame, capacity,
      canWrite_write64, offset, length, BitVec.add_assoc]

end Discv5.DeriveKeys.ARM64
