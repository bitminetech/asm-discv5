import ImportedProofs.Secp256k1Sign.InitOpenARM64
import ImportedProofs.Secp256k1Sign.InitFields

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.IDVerify.ARM64 (run_cons address_effect)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxRecDepth 28000
set_option maxHeartbeats 3000000

theorem store_word (s : State) (r : Reg) (off : BitVec 64)
    (write : s.mem.canWrite (s.readReg64 .x20 + off) 8 = true) :
    runDecoded [.str .X64 r (.Offset .x20 off)] s =
      (s.setMem (s.mem.write64 (s.readReg64 .x20 + off) (s.readReg64 r))).advancePC := by
  simp [runDecoded,execInstWithSvc,execStr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,MemWidth.bytes,Memory.writeSized,write]

theorem clock_effect (s : State) {c : Config} (h : LoadedConfig s.mem (s.readReg64 .x19) c)
    (read : s.mem.canRead (s.readReg64 .x19 + 72#64) 8 = true)
    (write : s.mem.canWrite (s.readReg64 .x20 + 152#64) 8 = true)
    (next : (s.mem.write64 (s.readReg64 .x20 + 152) c.now.toBitVec).canWrite
      (s.readReg64 .x20 + 160#64) 8 = true) :
    let t := runDecoded timers s
    t.pc = s.pc + 16 ∧ t.status = s.status ∧ t.sp = s.sp ∧
    t.mem = clockStores s.mem (s.readReg64 .x20) c ∧
    ∀ r, r ≠ 9#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  dsimp only [timers]
  have ld : runDecoded [.ldr .W64 .X64 false .x9 (.Offset .x19 72)] s =
      (s.writeReg64 .x9 c.now.toBitVec).advancePC := by
    rw [← h.now]
    exact read_word s 9 19 72 (by decide) read
  rw [run_cons,ld,run_cons,store_word _ .x9 152 (by exact write),run_cons,address_effect,
    store_word _ .x9 160 (by exact next)]
  refine ⟨?_,rfl,rfl,?_,fun r hr => ?_⟩
  · change s.pc + 4 + 4 + 4 + 4 = _
    simp [BitVec.add_assoc]
  · simp [clockStores,State.advancePC,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write]
  · simp [State.advancePC,State.setMem,State.writeReg64,State.readReg64,RegFile.read,RegFile.write,hr]

end Discv5.Init.ARM64
