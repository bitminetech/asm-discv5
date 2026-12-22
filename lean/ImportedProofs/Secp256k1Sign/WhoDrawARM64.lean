import ImportedProofs.Secp256k1Sign.WhoMatchARM64
import ImportedProofs.Secp256k1Sign.WhoRandomARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 7000000
set_option maxRecDepth 48000

def drawArgs : Sample → List Instr
  | .key => [.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 28) 8),
   address (.gpr 23) (.gpr 28) 688,
   mov .x0 .x20,
   .moveWide .W64 .MOVZ .x1 13096 0,
   .addSubShift .W64 .ADD .x1 (.gpr 28) .x1 .LSL 0,
   .moveWide .W64 .MOVZ .x2 32 0]
  | .iv => [mov (.gpr 22) .x0,
   .moveWide .W64 .MOVZ .x9 1 0,
   .str .X64 .x9 (.Offset (.gpr 22) 104),
   .moveWide .W64 .MOVZ .x9 2 0,
   .str .X64 .x9 (.Offset (.gpr 21) 32),
   mov .x0 .x20,
   address .x1 .x21 0,
   .moveWide .W64 .MOVZ .x2 16 0]
  | .suffix => [mov .x0 .x20,
   address .x1 .x21 20,
   .moveWide .W64 .MOVZ .x2 8 0]

def publicArgs : List Instr :=
  [.moveWide .W64 .MOVZ .x0 13096 0,
   .addSubShift .W64 .ADD .x0 (.gpr 28) .x0 .LSL 0,
   .moveWide .W64 .MOVZ .x1 13128 0,
   .addSubShift .W64 .ADD .x1 (.gpr 28) .x1 .LSL 0]

theorem draw_decoded (l : LinkLayout) (d : Sample) :
    block l (.args d.edge) = drawArgs d := by cases d <;> rfl

theorem public_decoded (l : LinkLayout) : block l (.args .publicKey) = publicArgs := rfl

private theorem imm (s : State) (r : Reg) (v : BitVec 16) :
    runDecoded [.moveWide .W64 .MOVZ r v 0] s =
      (s.writeReg64 r (v.zeroExtend 64)).advancePC := by
  simp [runDecoded,execInstWithSvc,execMoveWide,State.writeReg]

private theorem add_offset (s : State) (r : Reg) :
    runDecoded [.addSubShift .W64 .ADD r (.gpr 28) r .LSL 0] s =
      (s.writeReg64 r (s.readReg64 (.gpr 28) + s.readReg64 r)).advancePC := by
  simp [runDecoded,execInstWithSvc,execAddSubShift,shiftVal,shift64,evalAddSub,
    State.readReg,State.writeReg,State.writeReg64,addWithCarry64_add]

private theorem store_word (s : State) (r : BitVec 5) (off : BitVec 64)
    (write : s.mem.canWrite (s.readReg64 (.gpr r) + off) 8 = true) :
    runDecoded [.str .X64 .x9 (.Offset (.gpr r) off)] s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr r) + off) (s.readReg64 .x9))).advancePC := by
  simp [runDecoded,execInstWithSvc,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,write]

theorem draw_key (s : State) (read : s.mem.canRead (s.readReg64 (.gpr 28) + 8) 8 = true) :
    let t := runDecoded (drawArgs .key) s
    t.pc = s.pc + 24 ∧ t.status = s.status ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.mem.read64 (s.readReg64 (.gpr 28) + 8) ∧
    t.readReg64 (.gpr 23) = s.readReg64 (.gpr 28) + 688 ∧ t.readReg64 .x0 = t.readReg64 .x20 ∧
    t.readReg64 .x1 = s.readReg64 (.gpr 28) + 13096 ∧ t.readReg64 .x2 = 32 := by
  rw [drawArgs,run_cons,read_word _ 20 28 8 (by decide) read,
    run_cons,address_effect,run_cons,move_effect,run_cons,imm,run_cons,add_offset,imm]
  simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,BitVec.add_assoc]

theorem public_key (s : State) :
    let t := runDecoded publicArgs s
    t.pc = s.pc + 16 ∧ t.status = s.status ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧ t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
    t.readReg64 .x0 = s.readReg64 (.gpr 28) + 13096 ∧ t.readReg64 .x1 = s.readReg64 (.gpr 28) + 13128 := by
  rw [publicArgs,run_cons,imm,run_cons,add_offset,run_cons,imm,add_offset]
  simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,BitVec.add_assoc]

theorem draw_iv (s : State)
    (first : s.mem.canWrite (s.readReg64 .x0 + 104) 8 = true)
    (second : (s.mem.write64 (s.readReg64 .x0 + 104) 1).canWrite (s.readReg64 .x21 + 32) 8 = true) :
    let t := runDecoded (drawArgs .iv) s
    t.pc = s.pc + 32 ∧ t.status = s.status ∧ t.sp = s.sp ∧ t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧ t.readReg64 .x21 = s.readReg64 .x21 ∧ t.readReg64 (.gpr 22) = s.readReg64 .x0 ∧
    t.mem = ((s.mem.write64 (s.readReg64 .x0 + 104) 1).write64 (s.readReg64 .x21 + 32) 2) ∧
    t.readReg64 .x0 = s.readReg64 .x20 ∧ t.readReg64 .x1 = s.readReg64 .x21 ∧ t.readReg64 .x2 = 16 := by
  rw [drawArgs,run_cons,move_effect,run_cons,imm,
    run_cons,store_word _ 22 104 (by exact first),run_cons,imm,
    run_cons,store_word _ 21 32 (by exact second),run_cons,move_effect,run_cons,address_effect,imm]
  simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc]

theorem draw_suffix (s : State) :
    let t := runDecoded (drawArgs .suffix) s
    t.pc = s.pc + 12 ∧ t.status = s.status ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧ t.readReg64 .x21 = s.readReg64 .x21 ∧ t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
    t.readReg64 .x0 = s.readReg64 .x20 ∧ t.readReg64 .x1 = s.readReg64 .x21 + 20 ∧ t.readReg64 .x2 = 8 := by
  rw [drawArgs,run_cons,move_effect,run_cons,address_effect,imm]
  simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,BitVec.add_assoc]

end Discv5.OnWhoareyou.ARM64
