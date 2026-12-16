import Proofs.Discv5NodesRecordARM64Select

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.Action.ARM64 (move_gpr add_gpr)

set_option maxRecDepth 11000
set_option maxHeartbeats 1200000

def endpointTarget (status : Address) : Site := if status ≠ 0#64 then 56 else 112

def endpointBranchTrace (base : Address) := [mark base 55]

def endpointBranch (base : Address) (s : State) :=
  s.setPC (sitePC base (endpointTarget (s.readReg64 .x0)))

theorem endpoint_branch {initial s : State} (entry : SaveEntry initial) (cursor : Cursor initial 55 s) :
    Replay initial.pc (continuation initial) s (endpointBranchTrace initial.pc) (endpointBranch initial.pc s) ∧
    Cursor initial (endpointTarget (s.readReg64 .x0)) (endpointBranch initial.pc s) := by
  have effect : (program initial.pc).evalInst instructions[(55 : Site).val]! s = endpointBranch initial.pc s := by
    change (if (s.readReg64 .x0 == 0#64) then s.setPC (s.pc + 228#64) else s.advancePC) = _
    unfold endpointBranch endpointTarget
    by_cases ok : s.readReg64 .x0 ≠ 0#64
    · rw [if_neg (by simp [ok]),if_pos ok]
      change s.setPC (s.pc+4#64) = _
      rw [cursor.pc,site_edge _ 55 56 _ rfl]
    · rw [if_pos (by simp [(show s.readReg64 .x0 = 0#64 from Classical.byContradiction ok)]),if_neg ok,cursor.pc,site_edge _ 55 112 _ rfl]
  have path := retire_at entry 55 cursor.image cursor.live cursor.pc effect
  have obs : observe s instructions[(55 : Site).val]! = mark initial.pc 55 :=
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cursor.pc
  rw [obs] at path
  exact ⟨path,rfl,cursor.live,cursor.image⟩

end Discv5.NodesRecord.ARM64
