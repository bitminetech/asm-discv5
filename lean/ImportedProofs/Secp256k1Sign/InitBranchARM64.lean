import ImportedProofs.Secp256k1Sign.InitOpenARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)

set_option maxRecDepth 30000
set_option maxHeartbeats 1900000

private theorem cbnz (s : State) (r : Reg) (off : Address) :
    runDecoded [.cbz .W64 true r off] s =
      if s.readReg64 r == 0 then s.advancePC else s.setPC (s.pc + off) := by
  simp [runDecoded,execInstWithSvc,State.readReg]

theorem key_check (s : State) (base : Address) (pc : s.pc = base + 68) :
    runDecoded keyTest s =
      ((s.writeReg64 .x9 (s.readReg64 .x0)).writeReg64 .x0 2).setPC
        (base + if s.readReg64 .x0 = 0#64 then 80 else 328) := by
  have invalid (q : State) :
      runDecoded [.moveWide .W64 .MOVZ .x0 2 0] q = (q.writeReg64 .x0 2).advancePC := rfl
  rw [keyTest,keyResult,List.cons_append,List.cons_append,List.nil_append,run_cons,move_effect,run_cons,invalid,cbnz]
  have reg : (((s.writeReg64 .x9 (s.readReg64 .x0)).advancePC.writeReg64 .x0 2).advancePC).readReg64 .x9 =
      s.readReg64 .x0 := by rfl
  rw [reg]
  by_cases h : s.readReg64 .x0 = 0#64 <;>
    simp [h,State.advancePC,State.setPC,pc,BitVec.add_assoc,State.writeReg64]

theorem status_check (s : State) (base : Address) (pc : s.pc = base + 292) :
    runDecoded status s = s.setPC (base + if s.readReg64 .x0 = 0#64 then 296 else 328) := by
  rw [status,cbnz]
  by_cases h : s.readReg64 .x0 = 0#64 <;> simp [h,State.advancePC,State.setPC,pc,BitVec.add_assoc]

theorem success (s : State) :
    runDecoded ok s = (s.writeReg64 .x0 0).advancePC := rfl

end Discv5.Init.ARM64
