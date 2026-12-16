import Proofs.Discv5NodesRecordARM64ScanStart

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.Action.ARM64 (move_gpr add_gpr)

set_option maxRecDepth 11000
set_option maxHeartbeats 1200000

def countTarget (status : Address) : Site := if status ≠ 0#64 then 68 else 112

def countBranchTrace (base : Address) := [mark base 67]

def countBranch (base : Address) (s : State) :=
  s.setPC (sitePC base (countTarget (s.readReg64 (.gpr 10#5))))

theorem count_branch {initial s : State} (entry : SaveEntry initial) (cursor : Cursor initial 67 s) :
    Replay initial.pc (continuation initial) s (countBranchTrace initial.pc) (countBranch initial.pc s) ∧
    Cursor initial (countTarget (s.readReg64 (.gpr 10#5))) (countBranch initial.pc s) := by
  have effect : (program initial.pc).evalInst instructions[(67 : Site).val]! s = countBranch initial.pc s := by
    change (if (s.readReg64 (.gpr 10#5) == 0#64) then s.setPC (s.pc + 180#64) else s.advancePC) = _
    unfold countBranch countTarget
    by_cases ok : s.readReg64 (.gpr 10#5) ≠ 0#64
    · rw [if_neg (fun h => ok (beq_iff_eq.mp h)),if_pos ok]
      change s.setPC (s.pc+4#64) = _
      rw [cursor.pc,site_edge _ 67 68 _ rfl]
    · rw [if_pos (beq_iff_eq.mpr (Classical.byContradiction ok)),if_neg ok,cursor.pc,site_edge _ 67 112 _ rfl]
  have path := retire_at entry 67 cursor.image cursor.live cursor.pc effect
  have obs : observe s instructions[(67 : Site).val]! = mark initial.pc 67 :=
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cursor.pc
  rw [obs] at path
  exact ⟨path,rfl,cursor.live,cursor.image⟩

end Discv5.NodesRecord.ARM64
