import ImportedProofs.Secp256k1Sign.WhoBlocksARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)

set_option maxRecDepth 55000
set_option maxHeartbeats 3400000

theorem found_check (l : LinkLayout) (s : State) (base : Address) (pc : s.pc = base + 40) :
    runDecoded (block l (.test .found)) s =
      s.setPC (base + if s.readReg64 .x0 = 0#64 then 556 else 44) := by
  rw [show block l (.test .found) = [.cbz .W64 false .x0 516] from rfl]
  by_cases h : s.readReg64 .x0 = 0#64 <;>
    simp [runDecoded,execInstWithSvc,State.readReg,h,State.advancePC,State.setPC,pc,BitVec.add_assoc]

theorem key_check (l : LinkLayout) (s : State) (base : Address) (pc : s.pc = base + 108) :
    runDecoded (block l (.test .key)) s =
      s.setPC (base + if s.readReg64 .x0 = 0#64 then 112 else 556) := by
  rw [show block l (.test .key) = [.cbz .W64 true .x0 448] from rfl]
  by_cases h : s.readReg64 .x0 = 0#64 <;>
    simp [runDecoded,execInstWithSvc,State.readReg,h,State.advancePC,State.setPC,pc,BitVec.add_assoc]

theorem derived_check (l : LinkLayout) (s : State) (base : Address) (pc : s.pc = base + 180) :
    runDecoded (block l (.test .derived)) s =
      s.setPC (base + if s.readReg64 .x0 = 0#64 then 184 else 556) := by
  rw [show block l (.test .derived) = [.cbz .W64 true .x0 376] from rfl]
  by_cases h : s.readReg64 .x0 = 0#64 <;>
    simp [runDecoded,execInstWithSvc,State.readReg,h,State.advancePC,State.setPC,pc,BitVec.add_assoc]

theorem signed_check (l : LinkLayout) (s : State) (base : Address) (pc : s.pc = base + 220) :
    runDecoded (block l (.test .signed)) s =
      s.setPC (base + if s.readReg64 .x0 = 0#64 then 224 else 556) := by
  rw [show block l (.test .signed) = [.cbz .W64 true .x0 336] from rfl]
  by_cases h : s.readReg64 .x0 = 0#64 <;>
    simp [runDecoded,execInstWithSvc,State.readReg,h,State.advancePC,State.setPC,pc,BitVec.add_assoc]

theorem encoded_check (l : LinkLayout) (s : State) (base : Address) (pc : s.pc = base + 492) :
    runDecoded (block l (.test .encoded)) s =
      s.setPC (base + if s.readReg64 .x0 = 0#64 then 496 else 556) := by
  rw [show block l (.test .encoded) = [.cbz .W64 true .x0 64] from rfl]
  by_cases h : s.readReg64 .x0 = 0#64 <;>
    simp [runDecoded,execInstWithSvc,State.readReg,h,State.advancePC,State.setPC,pc,BitVec.add_assoc]

end Discv5.OnWhoareyou.ARM64
