import ImportedProofs.Secp256k1Sign.WhoPacketARM64
import ImportedProofs.Secp256k1Sign.WhoSequenceARM64


namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.P256.ModPow.ARM64 (address)
open Crypto.X25519.Mul.ARM64 (mov)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 7000000
set_option maxRecDepth 48000

open private put_word from ImportedProofs.Secp256k1Sign.WhoPacketARM64
open private imm from ImportedProofs.Secp256k1Sign.WhoDrawARM64

def attachArgs : List Instr :=
  [address .x9 .x21 200,
   .str .X64 .xzr (.Offset (.gpr 9) 16),
   .moveWide .W64 .MOVZ .x17 324 0,
   .str .X64 (.gpr 17) (.Offset (.gpr 9) 0),
   .moveWide .W64 .MOVZ .x17 24 0,
   .str .X64 (.gpr 17) (.Offset (.gpr 9) 8),
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 28) 224),
   .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 20) 104)]

theorem attach_decoded (l : LinkLayout) :
    (block l (.test .attach)).take 8 = attachArgs := rfl

theorem prepare_attach (s : State)
    (access0 : s.mem.canWrite (s.readReg64 .x21 + 216) 8 = true)
    (access1 : (s.mem.write64 (s.readReg64 .x21 + 216) 0).canWrite (s.readReg64 .x21 + 200) 8 = true)
    (access2 : ((s.mem.write64 (s.readReg64 .x21 + 216) 0).write64 (s.readReg64 .x21 + 200) 324).canWrite (s.readReg64 .x21 + 208) 8 = true)
    (access3 : (((s.mem.write64 (s.readReg64 .x21 + 216) 0).write64 (s.readReg64 .x21 + 200) 324).write64 (s.readReg64 .x21 + 208) 24).canRead (s.readReg64 (.gpr 28) + 224) 8 = true)
    (access4 : (((s.mem.write64 (s.readReg64 .x21 + 216) 0).write64 (s.readReg64 .x21 + 200) 324).write64 (s.readReg64 .x21 + 208) 24).canRead (s.readReg64 .x20 + 104) 8 = true) :
    let t := runDecoded attachArgs s
    t.pc = s.pc + 32 ∧
    t.status = s.status ∧
    t.mem = (((s.mem.write64 (s.readReg64 .x21 + 216) 0).write64 (s.readReg64 .x21 + 200) 324).write64 (s.readReg64 .x21 + 208) 24) ∧
    t.sp = s.sp ∧
    t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
    t.readReg64 .x9 = t.mem.read64 (s.readReg64 (.gpr 28) + 224) ∧
    t.readReg64 .x10 = t.mem.read64 (s.readReg64 .x20 + 104) := by
  rw [attachArgs,
    run_cons,address_effect,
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
    run_cons,read_word _ 9 28 224 (by decide) (by
      simpa (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
        State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc] using access3),read_word _ 10 20 104 (by decide) (by
      simpa (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
        State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc] using access4)]
  simp (config := {decide := true}) [State.advancePC,State.readReg64,State.writeReg64,
    State.setMem,RegFile.read,RegFile.write,BitVec.add_assoc]

end Discv5.OnWhoareyou.ARM64
