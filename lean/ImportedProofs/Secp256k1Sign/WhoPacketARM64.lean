import ImportedProofs.Secp256k1Sign.WhoDrawARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 1100000
set_option maxRecDepth 48000

open private imm add_offset from ImportedProofs.Secp256k1Sign.WhoDrawARM64

private theorem put_word (s : State) (d : Reg) (r : BitVec 5) (off : BitVec 64)
    (write : s.mem.canWrite (s.readReg64 (.gpr r) + off) 8 = true) :
    runDecoded [.str .X64 d (.Offset (.gpr r) off)] s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr r) + off) (s.readReg64 d))).advancePC := by
  simp [runDecoded,execInstWithSvc,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,write]

private theorem put_marker (s : State)
    (write : s.mem.canWrite (s.readReg64 .x19 + 124#64) 1 = true) :
    runDecoded [.str .B8 .x9 (.Offset .x19 124)] s =
      (s.setMem (s.mem.write8 (s.readReg64 .x19 + 124) ((s.readReg64 .x9).truncate 8))).advancePC := by
  simp [runDecoded,execInstWithSvc,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,write]

def copyRecordArgs : List Instr :=
  [.ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 20) 184),
   .str .X64 (.gpr 2) (.Offset (.gpr 21) 216),
   address .x0 .x21 224,
   address .x1 .x20 192]

theorem copy_record_decoded (l : LinkLayout) :
    block l (.args .copyRecord) = copyRecordArgs := rfl

theorem prepare_copy_record (s : State)
    (access0 : s.mem.canRead (s.readReg64 .x20 + 184) 8 = true)
    (access1 : s.mem.canWrite (s.readReg64 .x21 + 216) 8 = true) :
    let t := runDecoded copyRecordArgs s
    t.pc = s.pc + 16 ∧
    t.status = s.status ∧
    t.mem = (s.mem.write64 (s.readReg64 .x21 + 216) (s.mem.read64 (s.readReg64 .x20 + 184))) ∧
    t.sp = s.sp ∧
    t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
    t.readReg64 .x0 = s.readReg64 .x21 + 224 ∧
    t.readReg64 .x1 = s.readReg64 .x20 + 192 ∧
    t.readReg64 .x2 = s.mem.read64 (s.readReg64 .x20 + 184) := by
  rw [copyRecordArgs,
    run_cons,read_word _ 2 20 184 (by decide) (by exact access0),
    run_cons,put_word _ (.gpr 2) 21 216 (by exact access1),
    run_cons,address_effect,address_effect]
  simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc]

def encodeArgs : List Instr :=
  [.moveWide .W64 .MOVZ .x9 6776 0,
   .addSubShift .W64 .ADD .x9 (.gpr 28) .x9 .LSL 0,
   .str .X64 .xzr (.Offset (.gpr 9) 16),
   .moveWide .W64 .MOVZ .x17 1304 0,
   .str .X64 (.gpr 17) (.Offset (.gpr 9) 0),
   .moveWide .W64 .MOVZ .x17 24 0,
   .str .X64 (.gpr 17) (.Offset (.gpr 9) 8),
   mov .x0 .x21,
   mov .x1 .x19,
   address .x2 (.gpr 22) 72,
   .moveWide .W64 .MOVZ .x3 5472 0,
   .addSubShift .W64 .ADD .x3 (.gpr 28) .x3 .LSL 0,
   .moveWide .W64 .MOVZ .x4 6776 0,
   .addSubShift .W64 .ADD .x4 (.gpr 28) .x4 .LSL 0]

theorem encode_decoded (l : LinkLayout) :
    block l (.args .encode) = encodeArgs := rfl

theorem prepare_encode (s : State)
    (access0 : s.mem.canWrite (s.readReg64 (.gpr 28) + 6776 + 16) 8 = true)
    (access1 : (s.mem.write64 (s.readReg64 (.gpr 28) + 6776 + 16) 0).canWrite (s.readReg64 (.gpr 28) + 6776 + 0) 8 = true)
    (access2 : ((s.mem.write64 (s.readReg64 (.gpr 28) + 6776 + 16) 0).write64 (s.readReg64 (.gpr 28) + 6776 + 0) 1304).canWrite (s.readReg64 (.gpr 28) + 6776 + 8) 8 = true) :
    let t := runDecoded encodeArgs s
    t.pc = s.pc + 56 ∧
    t.status = s.status ∧
    t.mem = (((s.mem.write64 (s.readReg64 (.gpr 28) + 6792) 0).write64 (s.readReg64 (.gpr 28) + 6776) 1304).write64 (s.readReg64 (.gpr 28) + 6784) 24) ∧
    t.sp = s.sp ∧
    t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
    t.readReg64 .x0 = s.readReg64 .x21 ∧
    t.readReg64 .x1 = s.readReg64 .x19 ∧
    t.readReg64 .x2 = s.readReg64 (.gpr 22) + 72 ∧
    t.readReg64 .x3 = s.readReg64 (.gpr 28) + 5472 ∧
    t.readReg64 .x4 = s.readReg64 (.gpr 28) + 6776 := by
  rw [encodeArgs,
    run_cons,imm,
    run_cons,add_offset,
    run_cons,put_word _ .xzr 9 16 (by
      simpa (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
        State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc] using access0),
    run_cons,imm,
    run_cons,put_word _ (.gpr 17) 9 0 (by
      simpa (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
        State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc] using access1),
    run_cons,imm,
    run_cons,put_word _ (.gpr 17) 9 8 (by
      simpa (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
        State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc] using access2),
    run_cons,move_effect,
    run_cons,move_effect,
    run_cons,address_effect,
    run_cons,imm,
    run_cons,add_offset,
    run_cons,imm,add_offset]
  simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc]

private theorem marker_value (s : State) :
    runDecoded [.moveWide .W32 .MOVZ .x9 2 0] s =
      (s.writeReg64 .x9 2).advancePC := by
  simp [runDecoded,execInstWithSvc,execMoveWide,State.writeReg]

def resendArgs : List Instr :=
  [.moveWide .W32 .MOVZ .x9 2 0,
   .str .B8 .x9 (.Offset .x19 124),
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 28) 24),
   address .x9 .x9 1000,
   .str .X64 (.gpr 9) (.Offset (.gpr 19) 128),
   mov .x0 (.gpr 28),
   mov .x1 .x19]

theorem resend_decoded (l : LinkLayout) :
    block l (.args .resend) = resendArgs := rfl

theorem prepare_resend (s : State)
    (access0 : s.mem.canWrite (s.readReg64 .x19 + 124) 1 = true)
    (access1 : (s.mem.write8 (s.readReg64 .x19 + 124) 2).canRead (s.readReg64 (.gpr 28) + 24) 8 = true)
    (access2 : (s.mem.write8 (s.readReg64 .x19 + 124) 2).canWrite (s.readReg64 .x19 + 128) 8 = true) :
    let t := runDecoded resendArgs s
    t.pc = s.pc + 28 ∧
    t.status = s.status ∧
    t.mem = ((s.mem.write8 (s.readReg64 .x19 + 124) 2).write64 (s.readReg64 .x19 + 128) ((s.mem.write8 (s.readReg64 .x19 + 124) 2).read64 (s.readReg64 (.gpr 28) + 24) + 1000)) ∧
    t.sp = s.sp ∧
    t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
    t.readReg64 .x0 = s.readReg64 (.gpr 28) ∧
    t.readReg64 .x1 = s.readReg64 .x19 := by
  rw [resendArgs,run_cons,marker_value,
    run_cons,put_marker _ (by exact access0),
    run_cons,read_word _ 9 28 24 (by decide) (by exact access1),
    run_cons,address_effect,
    run_cons,put_word _ (.gpr 9) 19 128 (by exact access2),
    run_cons,move_effect,move_effect]
  simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc]

end Discv5.OnWhoareyou.ARM64
