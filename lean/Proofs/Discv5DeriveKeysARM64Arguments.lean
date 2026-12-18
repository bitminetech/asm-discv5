import Proofs.Discv5DeriveKeysARM64Blocks

namespace Discv5.DeriveKeys.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.X25519.Mul.ARM64 (mov)

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

def Setup.prepare (b : Setup) (s : State) : State := runDecoded b.code s

def Setup.arguments (s : State) : Setup → BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64
  | .salt => (s.sp + 88#64, s.readReg64 .x21, 63, s.readReg64 .x3, s.readReg64 .x4)
  | .extract => (s.sp + 64#64, s.sp, s.sp + 152#64, s.sp + 312#64, s.readReg64 .x4)
  | .label => (s.sp + 368#64, s.pc - 268#64, 26, s.readReg64 .x3, s.readReg64 .x4)
  | .ids => (s.readReg64 .x0, s.readReg64 .x22, 64, s.readReg64 .x3, s.readReg64 .x4)
  | .expand => (s.sp + 288#64, s.sp + 344#64, s.sp + 464#64, s.sp + 472#64, s.sp + 696#64)

def Setup.memory (s : State) (b : Setup) :=
  match b with
  | .salt =>
    let m := s.mem.write64 (s.sp + 80#64) 63
    let m := m.write64 (s.sp + 64#64) 88
    let m := m.write64 (s.sp + 72#64) 24
    m
  | .extract =>
    let m := s.mem.write64 (s.sp + 152#64) 136
    let m := m.write64 (s.sp + 304#64) 32
    let m := m.write64 (s.sp + 288#64) 56
    let m := m.write64 (s.sp + 296#64) 24
    m
  | .label =>
    let m := s.mem.write64 (s.sp + 360#64) 90
    let m := m.write64 (s.sp + 344#64) 120
    let m := m.write64 (s.sp + 352#64) 24
    m
  | .ids => s.mem
  | .expand =>
    let m := s.mem.write64 (s.sp + 464#64) 32
    let m := m.write64 (s.sp + 472#64) 224
    let m := m.write64 (s.sp + 712#64) 0
    let m := m.write64 (s.sp + 696#64) 56
    let m := m.write64 (s.sp + 704#64) 24
    m

def Setup.writable (s : State) : Setup → Prop
  | .salt =>
    s.mem.canWrite (s.sp + 80#64) 8 = true ∧
    s.mem.canWrite (s.sp + 64#64) 8 = true ∧
    s.mem.canWrite (s.sp + 72#64) 8 = true
  | .extract =>
    s.mem.canWrite (s.sp + 152#64) 8 = true ∧
    s.mem.canWrite (s.sp + 304#64) 8 = true ∧
    s.mem.canWrite (s.sp + 288#64) 8 = true ∧
    s.mem.canWrite (s.sp + 296#64) 8 = true
  | .label =>
    s.mem.canWrite (s.sp + 360#64) 8 = true ∧
    s.mem.canWrite (s.sp + 344#64) 8 = true ∧
    s.mem.canWrite (s.sp + 352#64) 8 = true
  | .ids => True
  | .expand =>
    s.mem.canWrite (s.sp + 464#64) 8 = true ∧
    s.mem.canWrite (s.sp + 472#64) 8 = true ∧
    s.mem.canWrite (s.sp + 712#64) 8 = true ∧
    s.mem.canWrite (s.sp + 696#64) 8 = true ∧
    s.mem.canWrite (s.sp + 704#64) 8 = true

def Setup.length : Setup → Nat
  | .salt => 36
  | .extract => 48
  | .label => 36
  | .ids => 8
  | .expand => 60

structure Prepared (b : Setup) (s t : State) : Prop where
  pc : t.pc = s.pc + BitVec.ofNat 64 b.length
  stack : t.sp = s.sp
  args : (t.readReg64 .x0, t.readReg64 .x1, t.readReg64 .x2, t.readReg64 .x3, t.readReg64 .x4) = b.arguments s
  held : (t.readReg64 .x19, t.readReg64 .x20, t.readReg64 .x21, t.readReg64 .x22, t.readReg64 .x23) =
    (s.readReg64 .x19, s.readReg64 .x20, s.readReg64 .x21, s.readReg64 .x22, s.readReg64 .x23)
  memory : t.mem = b.memory s
  live : t.status = s.status

theorem Setup.length_eq (b : Setup) : b.offset + b.length = b.edge.offset := by
  cases b <;> rfl

set_option linter.unusedSimpArgs false in
private theorem salt_effect (s : State)
    (aligned : s.sp &&& 15#64 = 0#64) (access : Setup.writable s .salt) :
    Prepared .salt s (Setup.prepare .salt s) := by
  obtain ⟨h0, h1, h2⟩ := access
  constructor <;> simp (config := {decide := true})
    [Setup.prepare, Setup.code, saltCode, Setup.arguments, Setup.length, Setup.memory,
      header, literal, address, mov, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub,
      execLogicalShift, evalLogical, shiftVal, shift64, checkRegSPAligned, checkAddrSPAligned,
      execMoveWide, execStr, evalAddrMode, AddrMode.baseReg, Memory.writeSized, State.spAligned,
      State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.advancePC,
      State.setPC, State.setMem, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2, Reg.x3,
      Reg.x4, Reg.x9, Reg.x17, Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x23, addWithCarry64_add,
      canWrite_write64, BitVec.add_assoc, BitVec.sub_eq_add_neg, aligned, h0, h1, h2]

set_option linter.unusedSimpArgs false in
private theorem extract_effect (s : State)
    (aligned : s.sp &&& 15#64 = 0#64) (access : Setup.writable s .extract) :
    Prepared .extract s (Setup.prepare .extract s) := by
  obtain ⟨h0, h1, h2, h3⟩ := access
  constructor <;> simp (config := {decide := true})
    [Setup.prepare, Setup.code, extractCode, Setup.arguments, Setup.length, Setup.memory,
      header, literal, address, mov, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub,
      execLogicalShift, evalLogical, shiftVal, shift64, checkRegSPAligned, checkAddrSPAligned,
      execMoveWide, execStr, evalAddrMode, AddrMode.baseReg, Memory.writeSized, State.spAligned,
      State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.advancePC,
      State.setPC, State.setMem, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2, Reg.x3,
      Reg.x4, Reg.x9, Reg.x17, Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x23, addWithCarry64_add,
      canWrite_write64, BitVec.add_assoc, BitVec.sub_eq_add_neg, aligned, h0, h1, h2, h3]

private theorem label_suffix (s : State) :
    runDecoded [.adr false .x1 (-0x128), literal .x2 26] s =
      ((s.writeReg64 .x1 (s.pc - 296#64)).writeReg64 .x2 26).setPC (s.pc + 8#64) := by
  simp [runDecoded, literal, execInstWithSvc, execMoveWide, State.advancePC,
    State.setPC, State.writeReg, State.writeReg64, BitVec.sub_eq_add_neg, BitVec.add_assoc]

set_option linter.unusedSimpArgs false in
private theorem label_effect (s : State)
    (aligned : s.sp &&& 15#64 = 0#64) (access : Setup.writable s .label) :
    Prepared .label s (Setup.prepare .label s) := by
  obtain ⟨h0, h1, h2⟩ := access
  change Prepared .label s (runDecoded
    (([literal .x9 90, .str .W64 .x9 (.Offset .sp 360)] ++ header .sp 344 120 ++
       [address .x0 .sp 368]) ++ [.adr false .x1 (-0x128), literal .x2 26]) s)
  rw [Crypto.Poly1305.ARM64.run_append, label_suffix]
  constructor <;> simp (config := {decide := true})
    [Setup.arguments, Setup.length, Setup.memory,
      header, literal, address, mov, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub,
      execLogicalShift, evalLogical, shiftVal, shift64, checkRegSPAligned, checkAddrSPAligned,
      execMoveWide, execStr, evalAddrMode, AddrMode.baseReg, Memory.writeSized, State.spAligned,
      State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.advancePC,
      State.setPC, State.setMem, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2, Reg.x3,
      Reg.x4, Reg.x9, Reg.x17, Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x23, addWithCarry64_add,
      canWrite_write64, BitVec.add_assoc, BitVec.sub_eq_add_neg, aligned, h0, h1, h2]

set_option linter.unusedSimpArgs false in
private theorem ids_effect (s : State) :
    Prepared .ids s (Setup.prepare .ids s) := by
  constructor <;> simp (config := {decide := true})
    [Setup.prepare, Setup.code, idsCode, Setup.arguments, Setup.length, Setup.memory,
      header, literal, address, mov, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub,
      execLogicalShift, evalLogical, shiftVal, shift64, checkRegSPAligned, checkAddrSPAligned,
      execMoveWide, execStr, evalAddrMode, AddrMode.baseReg, Memory.writeSized, State.spAligned,
      State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.advancePC,
      State.setPC, State.setMem, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2, Reg.x3,
      Reg.x4, Reg.x9, Reg.x17, Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x23, addWithCarry64_add,
      canWrite_write64, BitVec.add_assoc, BitVec.sub_eq_add_neg]

set_option linter.unusedSimpArgs false in
private theorem expand_effect (s : State)
    (aligned : s.sp &&& 15#64 = 0#64) (access : Setup.writable s .expand) :
    Prepared .expand s (Setup.prepare .expand s) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := access
  constructor <;> simp (config := {decide := true})
    [Setup.prepare, Setup.code, expandCode, Setup.arguments, Setup.length, Setup.memory,
      header, literal, address, mov, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub,
      execLogicalShift, evalLogical, shiftVal, shift64, checkRegSPAligned, checkAddrSPAligned,
      execMoveWide, execStr, evalAddrMode, AddrMode.baseReg, Memory.writeSized, State.spAligned,
      State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.advancePC,
      State.setPC, State.setMem, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2, Reg.x3,
      Reg.x4, Reg.x9, Reg.x17, Reg.x19, Reg.x20, Reg.x21, Reg.x22, Reg.x23, addWithCarry64_add,
      canWrite_write64, BitVec.add_assoc, BitVec.sub_eq_add_neg, aligned, h0, h1, h2, h3, h4]

theorem Setup.effect (b : Setup) (s : State)
    (aligned : s.sp &&& 15#64 = 0#64) (access : b.writable s) :
    Prepared b s (b.prepare s) := by
  cases b with
  | salt => exact salt_effect s aligned access
  | extract => exact extract_effect s aligned access
  | label => exact label_effect s aligned access
  | ids => exact ids_effect s
  | expand => exact expand_effect s aligned access

end Discv5.DeriveKeys.ARM64
