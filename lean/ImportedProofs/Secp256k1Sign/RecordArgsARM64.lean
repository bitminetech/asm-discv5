import ImportedProofs.Secp256k1Sign.RecordWriteARM64
import ImportedProofs.Secp256k1Sign.RecordResult

namespace Discv5.RecordBuild.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.IDVerify.ARM64 (address_effect run_cons)

set_option maxRecDepth 25000
set_option maxHeartbeats 1500000

theorem table_effect (s : State) (read : s.mem.canRead (s.readReg64 .x19 + 496) 8 = true) :
    let t := runDecoded table s
    t.pc = s.pc + 8 ∧ t.sp = s.sp ∧ t.status = s.status ∧ t.mem = s.mem ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x19 = s.readReg64 .x19 ∧
      t.readReg64 .x21 = s.mem.read64 (s.readReg64 .x19 + 496) ∧
      t.readReg64 .x22 = s.readReg64 .x19 + 504 := by
  unfold table Reg.x21 Reg.x19
  rw [run_cons, read_word _ 21#5 19#5 496 (by decide) read, address_effect]
  simp (config := {decide := true}) [State.advancePC,State.writeReg64,State.readReg64,
    RegFile.read,RegFile.write,BitVec.add_assoc]

theorem read_length (s : State) (off : BitVec 64)
    (readable : s.mem.canRead (s.readReg64 .x22 + off) 1 = true) :
    runDecoded [.ldr .W32 .B8 false .x2 (.Offset .x22 off)] s =
      (s.writeReg64 .x2 ((s.mem.read8 (s.readReg64 .x22 + off)).zeroExtend 64)).advancePC := by
  simp [runDecoded,execInstWithSvc,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    MemWidth.bytes,Memory.readSized,State.writeReg,State.writeReg64,readable]

def args (part : Part) := match part with
  | .key => keyArgs
  | .value => valueArgs

def fieldCall (l : LinkLayout) (base : BitVec 64) (part : Part) (s : State) :=
  child l base part.edge (runDecoded (args part) s)

structure FieldArgs (l : LinkLayout) (base : BitVec 64) (part : Part) (s t : State) : Prop where
  targetPC : t.pc = target l base part.edge
  link : t.readReg64 .lr = s.pc + 12
  stack : t.sp = s.sp
  live : t.status = s.status
  memory : t.mem = s.mem
  pointer : t.readReg64 .x0 = s.readReg64 .x0
  source : t.readReg64 .x1 = part.dataAddress (s.readReg64 .x22)
  size : t.readReg64 .x2 = (s.mem.read8 (part.sizeAddress (s.readReg64 .x22))).zeroExtend 64
  state : t.readReg64 .x19 = s.readReg64 .x19
  remaining : t.readReg64 .x21 = s.readReg64 .x21
  slot : t.readReg64 .x22 = s.readReg64 .x22

theorem field_args (l : LinkLayout) (base : BitVec 64) (part : Part) (s : State)
    (read : s.mem.canRead (part.sizeAddress (s.readReg64 .x22)) 1 = true) :
    FieldArgs l base part s (fieldCall l base part s) := by
  cases part <;> unfold fieldCall args
  · rw [keyArgs,run_cons,address_effect,read_length _ 0 (by exact read)]
    constructor <;> try rfl
    change s.pc + 4#64 + 4#64 + 4#64 = _
    simp [BitVec.add_assoc]
  · rw [valueArgs,run_cons,address_effect,read_length _ 1 (by exact read)]
    constructor <;> try rfl
    change s.pc + 4#64 + 4#64 + 4#64 = _
    simp [BitVec.add_assoc]

end Discv5.RecordBuild.ARM64
