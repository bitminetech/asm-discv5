import ImportedProofs.Discv5MessageDecrypt.ARM64.Link
import Proofs.Discv5ActionARM64Scalar

namespace Discv5.MessageDecrypt.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_sub)
open Crypto.HMACSHA256.ARM64 (saveCode frameMem enteredState enter_code)
open Discv5.Action.ARM64 (move_gpr load_gpr)

def privateStack (s : State) : BitVec 64 := s.sp - 1408#64

def setupInstructions : List Instr :=
  saveCode 96#64 ++
    [.addSubImm .W64 .SUB .sp .sp 1312 false,
      .logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0,
      .logicalShift .W64 .ORR .x20 .xzr .x1 .LSL 0,
      .logicalShift .W64 .ORR .x21 .xzr .x2 .LSL 0,
      .logicalShift .W64 .ORR .x22 .xzr .x3 .LSL 0,
      .moveWide .W64 .MOVZ .x0 7 0,
      .ldr .W64 .X64 false .x23 (.Offset .x19 544#64),
      .ldr .W64 .X64 false .x24 (.Offset .x21 16#64)]

theorem setup_decoded (calls : CallWords) :
    ((words calls).take 15).map decode = setupInstructions.map some := by
  exact (show ((words ⟨0, 0⟩).take 15).map decode = setupInstructions.map some from by decide +kernel)

def headerCountAddress (s : State) : BitVec 64 := s.readReg64 .x0 + 544#64

def packetCountAddress (s : State) : BitVec 64 := s.readReg64 .x2 + 16#64

def setupRegisters (s : State) : State :=
  let t := (enteredState s 96#64).writeReg64 .sp (privateStack s)
  let h := t.writeReg64 .x19 (s.readReg64 .x0)
  let k := h.writeReg64 .x20 (s.readReg64 .x1)
  let p := k.writeReg64 .x21 (s.readReg64 .x2)
  let m := p.writeReg64 .x22 (s.readReg64 .x3)
  (m.writeReg64 .x0 7#64).setPC (s.pc + 52#64)

def startGuard (s : State) : State :=
  let t := setupRegisters s
  ((t.writeReg64 .x23 (t.mem.read64 (headerCountAddress s))).writeReg64 .x24
    (t.mem.read64 (packetCountAddress s))).setPC (s.pc + 60#64)

private theorem runDecoded_append (front tail : List Instr) (s : State) :
    runDecoded (front ++ tail) s = runDecoded tail (runDecoded front s) := by
  induction front generalizing s with
  | nil => rfl
  | cons op rest ih => exact ih _

set_option maxHeartbeats 3300000 in
set_option maxRecDepth 8192 in
set_option linter.unusedSimpArgs false in
theorem setup_effect (s : State) (aligned : s.spAligned = true)
    (saveAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (rdHeader : (frameMem s 96#64).canRead (headerCountAddress s) 8 = true)
    (rdPacket : (frameMem s 96#64).canRead (packetCountAddress s) 8 = true) :
    runDecoded setupInstructions s = startGuard s := by
  have saved := enter_code s 96#64 aligned saveAligned writable
  unfold setupInstructions
  rw [runDecoded_append, saved]
  let t := enteredState s 96#64
  have allocate : (AddWithCarry64 (s.sp - 96#64) (~~~1312#64) true).1 = privateStack s := by
    rw [addWithCarry64_sub, privateStack, BitVec.sub_sub]
    rfl
  have setup :
      runDecoded [.addSubImm .W64 .SUB .sp .sp 1312 false,
        .logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0,
        .logicalShift .W64 .ORR .x20 .xzr .x1 .LSL 0,
        .logicalShift .W64 .ORR .x21 .xzr .x2 .LSL 0,
        .logicalShift .W64 .ORR .x22 .xzr .x3 .LSL 0,
        .moveWide .W64 .MOVZ .x0 7 0] t = setupRegisters s := by
    change (AddWithCarry64 (s.sp - 96#64) 18446744073709550303#64 true).1 = _ at allocate
    simp (config := {decide := true}) [t, enteredState, privateStack, setupRegisters, runDecoded,
      execInstWithSvc, execAddSubImm, evalAddSub, State.advancePC, State.setPC, State.readReg,
      State.readReg64, State.writeReg64, State.writeReg, execLogicalShift, evalLogical, shiftVal,
      shift64, execMoveWide, State.setMem, RegFile.write, RegFile.read, allocate, BitVec.add_assoc]
  have split : runDecoded
      [.addSubImm .W64 .SUB .sp .sp 1312 false,
       .logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0,
       .logicalShift .W64 .ORR .x20 .xzr .x1 .LSL 0,
       .logicalShift .W64 .ORR .x21 .xzr .x2 .LSL 0,
       .logicalShift .W64 .ORR .x22 .xzr .x3 .LSL 0,
       .moveWide .W64 .MOVZ .x0 7 0,
       .ldr .W64 .X64 false .x23 (.Offset .x19 544#64),
       .ldr .W64 .X64 false .x24 (.Offset .x21 16#64)] t =
    runDecoded [.ldr .W64 .X64 false .x23 (.Offset .x19 544#64), .ldr .W64 .X64 false .x24 (.Offset .x21 16#64)]
      (setupRegisters s) := by
    rw [← setup]
    rfl
  rw [split]
  let u := setupRegisters s
  have headerAddress : u.readReg64 .x19 + 544#64 = headerCountAddress s := by
    simp (config := {decide := true}) [u, setupRegisters, enteredState, State.readReg64,
      State.writeReg64, State.setPC, State.setMem, RegFile.read, RegFile.write, headerCountAddress]
  have packetAddress : u.readReg64 .x21 + 16#64 = packetCountAddress s := by
    simp (config := {decide := true}) [u, setupRegisters, enteredState, State.readReg64,
      State.writeReg64, State.setPC, State.setMem, RegFile.read, RegFile.write, packetCountAddress]
  have firstAccess : u.mem.canRead (u.readReg64 .x19 + 544#64) 8 = true := by
    rw [headerAddress]
    exact rdHeader
  let afterHeader := (u.writeReg64 .x23 (u.mem.read64 (headerCountAddress s))).advancePC
  have secondAddress : afterHeader.readReg64 .x21 + 16#64 = packetCountAddress s := by
    have same : afterHeader.readReg64 .x21 = u.readReg64 .x21 := by
      simp [afterHeader, State.advancePC, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]
    rw [same, packetAddress]
  have secondAccess : afterHeader.mem.canRead (afterHeader.readReg64 .x21 + 16#64) 8 = true := by
    rw [secondAddress]
    exact rdPacket
  have first := load_gpr 0#64 u 23 19 544#64 firstAccess
  have second := load_gpr 0#64 afterHeader 24 21 16#64 secondAccess
  change execInstWithSvc noSyscalls (.ldr .W64 .X64 false .x23 (.Offset .x19 544#64)) u =
    (u.writeReg64 .x23 (u.mem.read64 (u.readReg64 .x19 + 544#64))).advancePC at first
  change execInstWithSvc noSyscalls (.ldr .W64 .X64 false .x24 (.Offset .x21 16#64)) afterHeader =
    (afterHeader.writeReg64 .x24 (afterHeader.mem.read64 (afterHeader.readReg64 .x21 + 16#64))).advancePC at second
  rw [headerAddress] at first
  rw [secondAddress] at second
  change execInstWithSvc noSyscalls (.ldr .W64 .X64 false .x24 (.Offset .x21 16#64))
      (execInstWithSvc noSyscalls (.ldr .W64 .X64 false .x23 (.Offset .x19 544#64)) u) = _
  rw [show execInstWithSvc noSyscalls (.ldr .W64 .X64 false .x23 (.Offset .x19 544#64)) u = afterHeader from first]
  rw [show execInstWithSvc noSyscalls (.ldr .W64 .X64 false .x24 (.Offset .x21 16#64)) afterHeader = _ from second]
  simp [afterHeader, u, startGuard, setupRegisters, State.advancePC, State.setPC, State.writeReg64,
    BitVec.add_assoc]

end Discv5.MessageDecrypt.ARM64
