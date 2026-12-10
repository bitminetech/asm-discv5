import Proofs.Discv5SetEndpointARM64Deterministic
import Proofs.Discv5EntrySetARM64Effects

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline
open Discv5.EntrySet.ARM64 (otherState)

def ordinary : Instr → Bool
  | .ldr .. | .ldp .. | .stp .. | .addSubImm .. | .logicalShift .. | .moveWide .. |
      .adr .. | .b .. | .bl .. | .bCond .. | .cbz .. | .condSelect .. | .ret .. => true
  | _ => false

private theorem other_reg (s : State) (w : Width) (r : Reg) (v : BitVec 64) :
    otherState (s.writeReg w r v) = otherState s := rfl

private theorem other_advance (s : State) : otherState s.advancePC = otherState s := rfl

set_option linter.unusedSimpArgs false in
private theorem other_instruction (p : Program) (s : State) (i : Instr) (allowed : ordinary i = true) :
    otherState (p.evalInst i s) = otherState s := by
  cases i <;> simp only [ordinary,Bool.false_eq_true] at allowed
  all_goals
    simp only [Program.evalInst,execInstWithSvc,execLdr,execLdp,execStp,execAddSubImm,execLogicalShift,
      execMoveWide,execCondSelect,other_reg,other_advance]
    repeat' first | rfl | split

private theorem own_ordinary (i : Site) : ordinary instructions[i.val]! = true :=
  (show ∀ j : Site, ordinary instructions[j.val]! = true from by decide +kernel) i

theorem replay_effects {s t : State} {base stop : Address} {events : List Event}
    (table : Equal Discv5.EntrySet.ARM64.requirements) (store : Equal Discv5.StoreBE.ARM64.requirements)
    (run : Replay base stop s events t) : otherState t = otherState s := by
  induction run with
  | done => rfl
  | next site _ _ _ _ _ ih => exact ih.trans (other_instruction _ _ _ (own_ordinary site))
  | @entrySet s u t events child site _ _ _ ready native _ ih =>
    have modeled := table.effects s u child ready native
    have kept : otherState u = otherState s := by
      rcases modeled with ⟨a,b,c,d,e,f,g,h⟩
      simp only [otherState,a,b,c,d,e,f,g,h]
    exact ih.trans kept
  | @storeBE s u t events child n _ _ ready native _ ih =>
    have modeled := store.abi (storeBEPC base) s u n child ready native
    have kept := congrArg otherState modeled.1
    exact ih.trans kept

end Discv5.SetEndpoint.ARM64
