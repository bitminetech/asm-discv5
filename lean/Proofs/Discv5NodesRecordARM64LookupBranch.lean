import Proofs.Discv5NodesRecordARM64LookupCalls

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.Action.ARM64 (move_gpr add_gpr)

set_option maxRecDepth 11000
set_option maxHeartbeats 1200000

def lookupTarget (status : Address) : Site := if status ≠ 0#64 then 93 else 106

def lookupBranchTrace (base : Address) := [mark base 92]

def lookupBranch (base : Address) (s : State) :=
  s.setPC (sitePC base (lookupTarget (s.readReg64 (.gpr 21#5))))

theorem lookup_branch {initial s : State} (entry : SaveEntry initial) (cursor : Cursor initial 92 s) :
    Replay initial.pc (continuation initial) s (lookupBranchTrace initial.pc) (lookupBranch initial.pc s) ∧
    Cursor initial (lookupTarget (s.readReg64 (.gpr 21#5))) (lookupBranch initial.pc s) := by
  have effect : (program initial.pc).evalInst instructions[(92 : Site).val]! s = lookupBranch initial.pc s := by
    change (if (s.readReg64 (.gpr 21#5) == 0#64) then s.setPC (s.pc + 56#64) else s.advancePC) = _
    unfold lookupBranch lookupTarget
    by_cases ok : s.readReg64 (.gpr 21#5) ≠ 0#64
    · rw [if_neg (fun h => ok (beq_iff_eq.mp h)),if_pos ok]
      change s.setPC (s.pc+4#64) = _
      rw [cursor.pc,site_edge _ 92 93 _ rfl]
    · rw [if_pos (beq_iff_eq.mpr (Classical.byContradiction ok)),if_neg ok,cursor.pc,site_edge _ 92 106 _ rfl]
  have path := retire_at entry 92 cursor.image cursor.live cursor.pc effect
  have obs : observe s instructions[(92 : Site).val]! = mark initial.pc 92 :=
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cursor.pc
  rw [obs] at path
  exact ⟨path,rfl,cursor.live,cursor.image⟩

def findTarget (status : Address) : Site := if status = 0#64 then 97 else 106

def findBranchTrace (base : Address) := [mark base 96]

def findBranch (base : Address) (s : State) :=
  s.setPC (sitePC base (findTarget (s.readReg64 .x0)))

theorem find_branch {initial s : State} (entry : SaveEntry initial) (cursor : Cursor initial 96 s) :
    Replay initial.pc (continuation initial) s (findBranchTrace initial.pc) (findBranch initial.pc s) ∧
    Cursor initial (findTarget (s.readReg64 .x0)) (findBranch initial.pc s) := by
  have effect : (program initial.pc).evalInst instructions[(96 : Site).val]! s = findBranch initial.pc s := by
    change (if (s.readReg64 .x0 == 0#64) != true then s.setPC (s.pc + 40#64) else s.advancePC) = _
    unfold findBranch findTarget
    by_cases ok : s.readReg64 .x0 = 0#64
    · rw [if_neg (by simp [ok]),if_pos ok]
      change s.setPC (s.pc+4#64) = _
      rw [cursor.pc,site_edge _ 96 97 _ rfl]
    · rw [if_pos (by simp [ok]),if_neg ok,cursor.pc,site_edge _ 96 106 _ rfl]
  have path := retire_at entry 96 cursor.image cursor.live cursor.pc effect
  have obs : observe s instructions[(96 : Site).val]! = mark initial.pc 96 :=
    congrArg (fun p => (⟨p,none,none⟩ : Access)) cursor.pc
  rw [obs] at path
  exact ⟨path,rfl,cursor.live,cursor.image⟩

end Discv5.NodesRecord.ARM64
