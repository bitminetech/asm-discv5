import ImportedProofs.Discv5MessageDecrypt.ARM64.Setup

namespace Discv5.MessageDecrypt.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Discv5.Model.Closer.ARM64 (add_exact)

set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

def copyArguments : List Instr :=
  [.str .X64 .x24 (.Offset .sp 16#64),
   .moveWide .W64 .MOVZ .x17 1304 0,
   .str .X64 .x17 (.Offset .sp 0#64),
   .moveWide .W64 .MOVZ .x17 24 0,
   .str .X64 .x17 (.Offset .sp 8#64),
   .ldr .W64 .X64 false .x9 (.Offset .x21 8#64),
   .addSubShift .W64 .ADD .x1 .x21 .x9 .LSL 0,
   .addSubShift .W64 .ADD .x1 .x1 .x23 .LSL 0,
   .addSubImm .W64 .ADD .x0 .sp 24 false,
   .logicalShift .W64 .ORR .x2 .xzr .x24 .LSL 0]

def gcmArguments : List Instr :=
  [.logicalShift .W64 .ORR .x0 .xzr .x20 .LSL 0,
   .addSubImm .W64 .ADD .x1 .x19 16 false,
   .addSubImm .W64 .ADD .x2 .sp 0 false,
   .addSubImm .W64 .ADD .x3 .x19 528 false,
   .logicalShift .W64 .ORR .x4 .xzr .x22 .LSL 0]

theorem copy_arguments_decoded (calls : CallWords) :
    (((words calls).drop 22).take 10).map decode = copyArguments.map some := by
  exact (show (((words ⟨0, 0⟩).drop 22).take 10).map decode = copyArguments.map some from by
    decide +kernel)

theorem gcm_arguments_decoded (calls : CallWords) :
    (((words calls).drop 33).take 5).map decode = gcmArguments.map some := by
  exact (show (((words ⟨0, 0⟩).drop 33).take 5).map decode = gcmArguments.map some from by
    decide +kernel)

theorem copy_decode_call (calls : CallWords) : decode (words calls)[32]! = decode calls.copy := rfl

theorem gcm_decode_call (calls : CallWords) : decode (words calls)[38]! = decode calls.gcm := rfl

def copyDescriptor (s : State) : Memory :=
  ((s.mem.write64 (s.sp + 16#64) (s.readReg64 .x24)).write64 s.sp 1304#64).write64
    (s.sp + 8#64) 24#64

def copySource (s : State) : BitVec 64 :=
  s.readReg64 .x21 + (copyDescriptor s).read64 (s.readReg64 .x21 + 8#64) + s.readReg64 .x23

def readyCopy (s : State) : State :=
  let t := s.setMem (copyDescriptor s)
  let t := t.writeReg64 .x17 24#64
  let t := t.writeReg64 .x9 (t.mem.read64 (s.readReg64 .x21 + 8#64))
  let t := t.writeReg64 .x1 (copySource s)
  let t := t.writeReg64 .x0 (s.sp + 24#64)
  let t := t.writeReg64 .x2 (s.readReg64 .x24)
  t.setPC (s.pc + 40#64)

def readyGcm (s : State) : State :=
  let t := s.writeReg64 .x0 (s.readReg64 .x20)
  let t := t.writeReg64 .x1 (s.readReg64 .x19 + 16#64)
  let t := t.writeReg64 .x2 s.sp
  let t := t.writeReg64 .x3 (s.readReg64 .x19 + 528#64)
  let t := t.writeReg64 .x4 (s.readReg64 .x22)
  t.setPC (s.pc + 20#64)

private theorem carry_add (left right : BitVec 64) :
    (AddWithCarry64 left right false).1 = left + right := add_exact left right

private theorem pc20 (pc : BitVec 64) :
    pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = pc + 20#64 := by bv_omega

private theorem pc40 (pc : BitVec 64) :
    pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = pc + 40#64 := by
  bv_omega

set_option maxHeartbeats 4500000 in
theorem gcm_arguments_effect (s : State) : runDecoded gcmArguments s = readyGcm s := by
  simp (config := {decide := true}) [gcmArguments, readyGcm, runDecoded,
    execInstWithSvc, execAddSubImm, evalAddSub, add_exact, execLogicalShift, evalLogical, shiftVal,
    shift64, State.readReg, State.readReg64, State.writeReg, State.writeReg64,
    State.advancePC, State.setPC, RegFile.read, RegFile.write, carry_add, pc20, pc40]

set_option maxHeartbeats 6000000 in
theorem copy_arguments_effect (s : State) (aligned : s.spAligned = true)
    (count : s.mem.canWrite (s.sp + 16#64) 8 = true)
    (capacity : s.mem.canWrite s.sp 8 = true)
    (offset : s.mem.canWrite (s.sp + 8#64) 8 = true)
    (packetOffset : (copyDescriptor s).canRead (s.readReg64 .x21 + 8#64) 8 = true) :
    runDecoded copyArguments s = readyCopy s := by
  simp only [State.spAligned] at aligned
  simp (config := {decide := true}) [copyDescriptor, State.readReg64, State.readReg, RegFile.read] at packetOffset
  simp (config := {decide := true}) [copyArguments, readyCopy, copySource, copyDescriptor, runDecoded,
    execInstWithSvc, execAddSubShift, execAddSubImm, evalAddSub, add_exact, execMoveWide, execLdr,
    execStr, execLogicalShift, evalLogical, shiftVal, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, State.spAligned, State.setMem, State.readReg, State.readReg64,
    State.writeReg, State.writeReg64, State.advancePC, State.setPC, RegFile.read, RegFile.write,
    aligned, count, capacity, offset, packetOffset, copyDescriptor, carry_add, pc40]
  funext i
  by_cases a : i = 1#5 <;> by_cases b : i = 17#5 <;> simp [a, b]

theorem branch_link_effect (target : BitVec 64) (s : State) :
    execInstWithSvc noSyscalls (.bl (target - s.pc)) s =
      (s.writeReg64 .lr (s.pc + 4#64)).setPC target := by
  have destination : s.pc + (target - s.pc) = target := by bv_omega
  change (s.writeReg64 .lr (s.pc + 4#64)).setPC (s.pc + (target - s.pc)) = _
  rw [destination]

end Discv5.MessageDecrypt.ARM64
