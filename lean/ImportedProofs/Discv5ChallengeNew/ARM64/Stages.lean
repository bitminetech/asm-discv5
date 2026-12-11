import ImportedProofs.Discv5ChallengeNew.ARM64.Arguments

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def strb (d : Reg) : Instr := .str .B8 d (.PostIndex .x0 1)

def endpointCode : List Instr :=
  [add .x0 .x19 32, add .x1 .x28 32, literal .x2 32]

def firstDrawCode : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .x28 24), add .x9 .x9 1,
   .str .X64 .x9 (.Offset .x19 64), mov .x0 .x21, add .x1 .x19 72, literal .x2 16]

def protocolSetup (delta : Word) : List Instr :=
  [add .x0 .x19 88, .adr false .x1 delta, literal .x2 6]

def protocolCode : List Instr := protocolSetup (-0x165c#64)

def nonceCode : List Instr :=
  [.moveWide .W32 .MOVZ .x9 0 0, strb .x9,
   .moveWide .W32 .MOVZ .x9 1 0, strb .x9, strb .x9, add .x1 .x22 16, literal .x2 12]

def secondDrawCode : List Instr :=
  [.moveWide .W32 .MOVZ .x9 0 0, strb .x9, .moveWide .W32 .MOVZ .x9 24 0, strb .x9,
   mov .x20 .x0, mov .x0 .x21, mov .x1 .x20, literal .x2 16]

def lookupCode : List Instr :=
  [mov .x0 .x28, add .x1 .x22 40]

def sequenceCode : List Instr :=
  [mov .x1 .x0, add .x0 .x20 16, literal .x2 8]

def leaveCode : List Instr :=
  [.ldp .W64 false .x27 .x28 (.Offset .sp 80),
   .ldp .W64 false .x25 .x26 (.Offset .sp 64),
   .ldp .W64 false .x23 .x24 (.Offset .sp 48),
   .ldp .W64 false .x21 .x22 (.Offset .sp 32),
   .ldp .W64 false .x19 .x20 (.Offset .sp 16),
   .ldp .W64 false .x29 .lr (.PostIndex .sp 96), .ret .lr]

theorem checked_stages :
    ([60, 76, 104, 120, 152, 188, 208, 224] : List Nat).zip
      [endpointCode, firstDrawCode, protocolCode, nonceCode, secondDrawCode,
        lookupCode, sequenceCode, leaveCode] |>.all
      (fun stage => Crypto.Poly1305.ARM64.checkStraightLine program stage.1 stage.2) := by
  decide +kernel

structure Args (s t : State) (x0 x1 x2 : Word) (len : Nat) (m : Memory) : Prop where
  pc : t.pc = site s.pc len
  sp : t.sp = s.sp
  live : t.status = s.status
  mem : t.mem = m
  x0 : t.readReg64 .x0 = x0
  x1 : t.readReg64 .x1 = x1
  x2 : t.readReg64 .x2 = x2

macro "solve_arguments" extras:Lean.Parser.Tactic.simpLemma,* : tactic =>
  `(tactic| constructor <;>
    simp (config := {decide := true}) [$extras,*, Memory.writeBytes, canWrite_write8, mov, add, literal, strb, runDecoded,
      Crypto.ChaCha20.ARM64.execute, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64, execAddSubImm,
      evalAddSub, execLdr, execStr, execMoveWide, checkRegSPAligned, checkAddrSPAligned,
      evalAddrMode, AddrMode.baseReg, Memory.readSized, Memory.writeSized, MemWidth.bytes,
      State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.setPC,
      State.advancePC, State.setMem, RegFile.read, RegFile.write, carry_add, site,
      BitVec.add_assoc, Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x28, Reg.x9])

theorem endpoint_arguments (s : State) :
    Args s (runDecoded endpointCode s) (s.readReg64 .x19 + 32#64)
      (s.readReg64 .x28 + 32#64) 32#64 12 s.mem := by
  solve_arguments endpointCode

theorem first_draw_arguments (s : State)
    (clockReadable : s.mem.canRead (s.readReg64 .x28 + 24#64) 8 = true)
    (slotWritable : s.mem.canWrite (s.readReg64 .x19 + 64#64) 8 = true) :
    Args s (runDecoded firstDrawCode s) (s.readReg64 .x21)
      (s.readReg64 .x19 + 72#64) 16#64 24
      (s.mem.write64 (s.readReg64 .x19 + 64#64)
        (s.mem.read64 (s.readReg64 .x28 + 24#64) + 1#64)) := by
  simp (config := {decide := true}) [State.readReg64, State.readReg, Reg.x19, Reg.x28, RegFile.read] at clockReadable slotWritable
  solve_arguments firstDrawCode, clockReadable, slotWritable

theorem protocol_setup_arguments (s : State) (delta : Word) :
    Args s (runDecoded (protocolSetup delta) s) (s.readReg64 .x19 + 88#64)
      (s.pc + 4#64 + delta) 6#64 12 s.mem := by
  solve_arguments protocolSetup

theorem protocol_arguments (s : State) :
    Args s (runDecoded protocolCode s) (s.readReg64 .x19 + 88#64)
      (s.pc + 4#64 + (-0x165c#64)) 6#64 12 s.mem :=
  protocol_setup_arguments s (-0x165c#64)

theorem nonce_arguments (s : State)
    (w0 : s.mem.canWrite (s.readReg64 .x0) 1 = true)
    (w1 : s.mem.canWrite (s.readReg64 .x0 + 1#64) 1 = true)
    (w2 : s.mem.canWrite (s.readReg64 .x0 + 2#64) 1 = true) :
    Args s (runDecoded nonceCode s) (s.readReg64 .x0 + 3#64)
      (s.readReg64 .x22 + 16#64) 12#64 28 (s.mem.writeBytes (s.readReg64 .x0) [0, 1, 1]) := by
  simp (config := {decide := true}) [State.readReg64, State.readReg, RegFile.read] at w0 w1 w2
  solve_arguments nonceCode, w0, w1, w2

theorem second_draw_arguments (s : State)
    (w0 : s.mem.canWrite (s.readReg64 .x0) 1 = true)
    (w1 : s.mem.canWrite (s.readReg64 .x0 + 1#64) 1 = true) :
    let t := runDecoded secondDrawCode s
    Args s t (s.readReg64 .x21) (s.readReg64 .x0 + 2#64) 16#64 32
      (s.mem.writeBytes (s.readReg64 .x0) [0, 24]) ∧
      t.readReg64 .x20 = s.readReg64 .x0 + 2#64 := by
  simp (config := {decide := true}) [State.readReg64, State.readReg, RegFile.read] at w0 w1
  constructor
  · solve_arguments secondDrawCode, w0, w1
  · simp (config := {decide := true}) [secondDrawCode, mov, literal, strb, runDecoded,
      Crypto.ChaCha20.ARM64.execute, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
      execMoveWide, execStr, checkRegSPAligned, checkAddrSPAligned, evalAddrMode, AddrMode.baseReg,
      Memory.writeSized, MemWidth.bytes, State.readReg64, State.readReg, State.writeReg64,
      State.writeReg, State.setPC, State.advancePC, State.setMem, RegFile.read, RegFile.write,
      BitVec.add_assoc, w0, w1, canWrite_write8]

theorem lookup_arguments (s : State) :
    Args s (runDecoded lookupCode s) (s.readReg64 .x28)
      (s.readReg64 .x22 + 40#64) (s.readReg64 .x2) 8 s.mem := by
  solve_arguments lookupCode

theorem sequence_arguments (s : State) :
    Args s (runDecoded sequenceCode s) (s.readReg64 .x20 + 16#64)
      (s.readReg64 .x0) 8#64 12 s.mem := by
  solve_arguments sequenceCode

end Discv5.ChallengeNew.ARM64
