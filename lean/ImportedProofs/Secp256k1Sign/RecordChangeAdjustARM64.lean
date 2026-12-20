import ImportedProofs.Secp256k1Sign.RecordChangeSequence
import ImportedProofs.Secp256k1Sign.RecordChangeCodeARM64
import ImportedProofs.Secp256k1Sign.RecordEntryARM64

namespace Discv5.RecordChange.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.RecordBuild.Change
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.ARM64 (read_word)
open Discv5.IDVerify.ARM64 (run_cons)

set_option maxHeartbeats 3000000
set_option maxRecDepth 32000

def op (up : Bool) : AddSubOp := if up then .ADD else .SUB

theorem adjust_reg (up : Bool) (s : State) :
    runDecoded [.addSubImm .W64 (op up) .x9 .x9 1 false] s =
      (s.writeReg64 .x9 (adjustWord up (s.readReg64 .x9))).advancePC := by
  cases up <;> simp [op,adjustWord,runDecoded,execInstWithSvc,execAddSubImm,evalAddSub,
    State.readReg,State.writeReg,State.writeReg64,addWithCarry64_add]
  rw [show (18446744073709551614#64 : BitVec 64) = ~~~1#64 from rfl,addWithCarry64_sub]

theorem adjust_store (s : State) (write : s.mem.canWrite (s.readReg64 .x20 + 104#64) 8 = true) :
    runDecoded [.str .X64 .x9 (.Offset .x20 104)] s =
      (s.setMem (s.mem.write64 (s.readReg64 .x20 + 104) (s.readReg64 .x9))).advancePC := by
  simp [runDecoded,execInstWithSvc,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,write]

variable {s : State}

theorem adjust_effect (up : Bool)
    (read : s.mem.canRead (s.readReg64 .x20 + 104) 8 = true)
    (write : s.mem.canWrite (s.readReg64 .x20 + 104) 8 = true) :
    let t := runDecoded (adjust (op up)) s
    t.pc = s.pc + 12 ∧ t.status = s.status ∧ t.sp = s.sp ∧
    t.mem = s.mem.write64 (s.readReg64 .x20 + 104)
      (adjustWord up (s.mem.read64 (s.readReg64 .x20 + 104))) ∧
    ∀ r, r ≠ 9#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  dsimp only [adjust]
  have ld : runDecoded [.ldr .W64 .X64 false .x9 (.Offset .x20 104)] s =
      (s.writeReg64 .x9 (s.mem.read64 (s.readReg64 .x20 + 104))).advancePC :=
    read_word s 9 20 104 (by decide) read
  rw [run_cons,ld,run_cons,adjust_reg]
  rw [adjust_store _ (by exact write)]
  refine ⟨?_,rfl,rfl,?_,fun r hr => ?_⟩
  · change s.pc + 4 + 4 + 4 = _
    simp [BitVec.add_assoc]
  · simp [State.advancePC,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write]
  · simp [State.advancePC,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,hr]

theorem adjust_bytes (up : Bool)
    (read : s.mem.canRead (s.readReg64 .x20 + 104) 8 = true)
    (write : s.mem.canWrite (s.readReg64 .x20 + 104) 8 = true)
    (seq : UInt64) (initial : Sequence (stateAt s.mem (s.readReg64 .x20)) seq) :
    Same (stateAt (runDecoded (adjust (op up)) s).mem (s.readReg64 .x20))
      (writeSeq (if up then seq+1 else seq-1) (stateAt s.mem (s.readReg64 .x20))) := by
  rw [(adjust_effect up read write).2.2.2.1]
  exact adjust_sequence up initial

end Discv5.RecordChange.ARM64
