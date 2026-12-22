import ImportedProofs.Secp256k1Sign.DatagramClearARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 8000000
set_option maxRecDepth 56000

open private imm from ImportedProofs.Secp256k1Sign.DatagramOpenARM64

theorem add_offset (s : State) (r : Reg) :
    runDecoded [.addSubShift .W64 .ADD r (.gpr 28) r .LSL 0] s =
      (s.writeReg64 r (s.readReg64 (.gpr 28) + s.readReg64 r)).advancePC := by
  simp [runDecoded,execInstWithSvc,execAddSubShift,shiftVal,shift64,evalAddSub,
    State.readReg,State.writeReg,State.writeReg64,addWithCarry64_add]

def packetArgs : List Instr :=
  [.moveWide .W64 .MOVZ .x20 8080 0,
   .addSubShift .W64 .ADD .x20 (.gpr 28) .x20 .LSL 0,
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 48),
   .str .X64 .x9 (.Offset (.gpr 20) 16),
   .moveWide .W64 .MOVZ (.gpr 17) 1304 0,
   .str .X64 (.gpr 17) (.Offset (.gpr 20) 0),
   .moveWide .W64 .MOVZ (.gpr 17) 24 0,
   .str .X64 (.gpr 17) (.Offset (.gpr 20) 8),
   address .x0 .x20 24,address .x1 .x19 56,
   .ldr .W64 .X64 false (.gpr 2) (.Offset (.gpr 19) 48)]

theorem packet_decoded (l : LinkLayout) : block l .packet = packetArgs := rfl

def incoming (s : State) := s.readReg64 (.gpr 28)
def eventLen (s : State) := s.readReg64 .x19 + 48
def countMem (s : State) := s.mem.write64 (incoming s + 8096) (s.mem.read64 (eventLen s))
def sizeMem (s : State) := (countMem s).write64 (incoming s + 8080) 1304
def offsetMem (s : State) := (sizeMem s).write64 (incoming s + 8088) 24

structure PacketAccess (s : State) : Prop where
  count : s.mem.canRead (eventLen s) 8 = true
  first : s.mem.canWrite (incoming s + 8096) 8 = true
  second : (countMem s).canWrite (incoming s + 8080) 8 = true
  third : (sizeMem s).canWrite (incoming s + 8088) 8 = true
  last : (offsetMem s).canRead (eventLen s) 8 = true

theorem packet_effect (s : State) (ok : PacketAccess s) :
    let t := runDecoded packetArgs s
    let p := incoming s
    t.pc = s.pc + 44 ∧ t.status = s.status ∧ t.sp = s.sp ∧
      t.readReg64 (.gpr 28) = p ∧ t.readReg64 .x19 = s.readReg64 .x19 ∧
      t.readReg64 .x20 = p+8080 ∧ t.mem = offsetMem s ∧ t.readReg64 .x0 = p+8104 ∧
      t.readReg64 .x1 = s.readReg64 .x19+56 ∧ t.readReg64 .x2 = t.mem.read64 (eventLen s) := by
  rw [packetArgs,run_cons,imm,run_cons,add_offset,
    run_cons,read_word _ 9 19 48 (by decide) (by exact ok.count),
    run_cons,put_word _ .x9 20 16 (by
      simpa (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
        RegFile.read,RegFile.write,BitVec.add_assoc,incoming] using ok.first),
    run_cons,imm,run_cons,put_word _ (.gpr 17) 20 0 (by
      simpa (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
        State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc,incoming,countMem,eventLen] using ok.second),
    run_cons,imm,run_cons,put_word _ (.gpr 17) 20 8 (by
      simpa (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
        State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc,incoming,countMem,eventLen,sizeMem] using ok.third),
    run_cons,address_effect,run_cons,address_effect,read_word _ 2 19 48 (by decide) (by
      simpa (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
        State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc,incoming,countMem,eventLen,sizeMem,offsetMem] using ok.last)]
  simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc,incoming,countMem,eventLen,sizeMem,offsetMem]

def decodeArgs : List Instr :=
  [mov .x0 .x20,.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 28) 8),
   address .x1 .x9 72,address .x2 (.gpr 28) 136]

theorem decode_decoded (l : LinkLayout) : block l .decode = decodeArgs := rfl

theorem decode_effect (s : State) (ok : s.mem.canRead (incoming s + 8) 8 = true) :
    let t := runDecoded decodeArgs s
    let p := incoming s
    t.pc = s.pc + 16 ∧ t.mem = s.mem ∧ t.status = s.status ∧ t.sp = s.sp ∧
      t.readReg64 (.gpr 28) = p ∧ t.readReg64 .x0 = s.readReg64 .x20 ∧
      t.readReg64 .x1 = s.mem.read64 (p+8) + 72 ∧ t.readReg64 .x2 = p+136 := by
  rw [decodeArgs,run_cons,move_effect,run_cons,read_word _ 9 28 8 (by decide) (by exact ok),
    run_cons,address_effect,address_effect]
  simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    RegFile.read,RegFile.write,BitVec.add_assoc,incoming]

end Discv5.OnDatagram.ARM64
