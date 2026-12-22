import ImportedProofs.Secp256k1Sign.StepQueueFetchARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Discv5.IDVerify.ARM64 (move_effect run_cons)
open Discv5.RecordBuild.ARM64 (read_word)

set_option maxHeartbeats 4400000
set_option maxRecDepth 36000

def loopCode : List Instr :=
  [.addSubShift .W64 .SUBS .xzr (.gpr 24) (.gpr 25) .LSL 0,.bCond .CS 96]

theorem loop_fragment (l : LinkLayout) {s : State} {base : Word} (pc : s.pc = base+560) :
    Fragment l base s loopCode :=
  .atIndex l 140 _ rfl (by decide +kernel) pc

theorem loop_effect (s : State) (base : Word) (pc : s.pc = base+560) :
    let t := runDecoded loopCode s
    t.pc = base + (if limit s ≤ position s then 660 else 568) ∧ Kept s t := by
  rw [show runDecoded loopCode s = _ from test_reg s .enough (.gpr 24) (.gpr 25) 96]
  refine ⟨?_,rfl,rfl,rfl,fun _ _ => rfl,rfl⟩
  simp [tested,Test.taken,State.setPC,position,limit,pc,BitVec.add_assoc,BitVec.le_def]
  split <;> rfl

end Discv5.Step.ARM64
